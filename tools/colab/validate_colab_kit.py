#!/usr/bin/env python3
"""Local (< 10s) validator for the Candidate 101 (s8s10-cdd101) Google Colab Runner Kit.

Verifies:
  1. JSON and nbformat 4.5 schema validity of `cdd101_colab_lean424_and_cdcl_runner.ipynb`
  2. Python AST validity across every code cell
  3. Embedded bash syntax & hygiene via AST extraction + quote-aware lexer/control-flow checks
     (plus opportunistic `bash -n` when a working POSIX bash is available)
  4. Zero secrets / tokens / credentials and zero local Windows paths across all kit deliverables
  5. Exact cross-reference parity against `s8s10-cdd101` paths, Lean 4.24.0 toolchain,
     16-token `rawForb` list, Sprint 66 module names, CUDA `v13` CLI flags, and Rust CDCL `v8` CLI flags
  6. `README_COLAB.md` completeness and `< 10s` execution budget

Outputs `colab_kit_validation.json` in the kit directory and exits 0 iff all checks pass.
"""

from __future__ import annotations

import ast
import json
import re
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Tuple

T0 = time.perf_counter()
KIT_DIR = Path(__file__).resolve().parent
WORKSPACE_ROOT = KIT_DIR.parent.parent
REPO_DIR = WORKSPACE_ROOT / "s8s10-cdd101"
SPRINT66_CDCL_DIR = WORKSPACE_ROOT / "sprint_66" / "05_nestl_window_and_atlas26"

NOTEBOOK_PATH = KIT_DIR / "cdd101_colab_lean424_and_cdcl_runner.ipynb"
README_PATH = KIT_DIR / "README_COLAB.md"
OUT_JSON_PATH = KIT_DIR / "colab_kit_validation.json"


def build_secret_patterns() -> List[Tuple[str, re.Pattern[str]]]:
    """Assemble secret/token detection regexes without embedding literal token prefixes."""
    specs = [
        ("github_classic_pat", r"\b" + "gh" + r"p_[A-Za-z0-9]{20,}\b"),
        ("github_fine_pat", r"\b" + "github_" + r"pat_[A-Za-z0-9_]{20,}\b"),
        ("google_api_key", r"\b" + "AI" + r"za[0-9A-Za-z\-_]{20,}\b"),
        ("google_oauth_token", r"\b" + "ya" + r"29\.[0-9A-Za-z\-_]{15,}\b"),
        ("openai_style_key", r"\b" + "s" + r"k-[A-Za-z0-9]{20,}\b"),
        ("bearer_token", r"\bBearer\s+[A-Za-z0-9\-._~+/]+=*\b"),
        ("pem_private_key", r"-----BEGIN\s+[A-Z ]*PRIVATE\s+KEY-----"),
        ("hardcoded_secret_kv", r"(?i)\b(client_secret|refresh_token|access_token|api_key)\s*[:=]\s*['\"][^'\"\s]{8,}['\"]"),
        ("hardcoded_password", r"(?i)\bpassword\s*[:=]\s*['\"][^'\"\s]{4,}['\"]"),
    ]
    return [(name, re.compile(pat)) for name, pat in specs]


def build_windows_path_patterns() -> List[Tuple[str, re.Pattern[str]]]:
    """Detect local Windows absolute paths or workstation directory names."""
    specs = [
        ("win_drive_backslash", r"(?<![A-Za-z0-9_])[A-Za-z]:\\"),
        ("win_drive_users_fwd", r"(?i)\b[A-Za-z]:/(Users|Documents|Program Files|Windows)/"),
        ("win_users_dir", r"(?i)\bUsers[/\\][A-Za-z0-9_.-]+"),
        ("local_workspace_name", "Bookkeeping" + " Research"),
    ]
    return [(name, re.compile(pat)) for name, pat in specs]


def strip_bash_comments_and_strings(line: str) -> str:
    """Remove single/double quoted string interiors and comments for keyword balance analysis."""
    out: List[str] = []
    i = 0
    n = len(line)
    in_sq = False
    in_dq = False
    while i < n:
        ch = line[i]
        if in_sq:
            if ch == "'":
                in_sq = False
            i += 1
        elif in_dq:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_dq = False
                i += 1
            else:
                i += 1
        else:
            if ch == "#":
                break
            if ch == "'":
                in_sq = True
                out.append(" ")
            elif ch == '"':
                in_dq = True
                out.append(" ")
            elif ch == "\\" and i + 1 < n:
                i += 2
                continue
            else:
                out.append(ch)
            i += 1
    return "".join(out)


def check_bash_script_syntax(name: str, script: str) -> Dict[str, Any]:
    """Deterministic quote-aware lexer & control-flow syntax checker for bash scripts."""
    errors: List[str] = []
    lines = script.splitlines()

    if "\r" in script:
        errors.append("Contains Windows CRLF line endings")
    if not lines or not lines[0].startswith("#!/usr/bin/env bash"):
        errors.append("Missing '#!/usr/bin/env bash' shebang on line 1")
    if not any(ln.strip() == "set -euo pipefail" for ln in lines[:5]):
        errors.append("Missing 'set -euo pipefail' strict header")

    # 1. Global quote balance across the full script (respecting escapes and comments)
    in_sq = False
    in_dq = False
    in_comment = False
    i = 0
    n = len(script)
    while i < n:
        ch = script[i]
        if in_comment:
            if ch == "\n":
                in_comment = False
            i += 1
            continue
        if in_sq:
            if ch == "'":
                in_sq = False
            i += 1
            continue
        if in_dq:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_dq = False
            i += 1
            continue
        if ch == "#":
            if i == 0 or script[i - 1] in (" ", "\t", "\n", ";"):
                in_comment = True
            i += 1
            continue
        if ch == "\\" and i + 1 < n:
            i += 2
            continue
        if ch == "'":
            in_sq = True
        elif ch == '"':
            in_dq = True
        i += 1
    if in_sq:
        errors.append("Unclosed single quote (') detected")
    if in_dq:
        errors.append('Unclosed double quote (") detected')

    # 2. Check trailing whitespace after line continuation backslash
    for idx, ln in enumerate(lines, start=1):
        if re.search(r"\\[ \t]+$", ln):
            errors.append(f"Line {idx}: trailing whitespace after backslash line-continuation")

    # 3. Check [[ ... ]], (( ... )), ${ ... }, and control-flow block balance
    if_depth = 0
    loop_depth = 0
    case_depth = 0
    for idx, raw_ln in enumerate(lines, start=1):
        cleaned = strip_bash_comments_and_strings(raw_ln)
        if "[[" in cleaned and "]]" not in cleaned:
            errors.append(f"Line {idx}: unmatched '[[' without ']]'")
        if "]]" in cleaned and "[[" not in cleaned:
            errors.append(f"Line {idx}: unmatched ']]' without '[['")
        if "((" in cleaned and "))" not in cleaned:
            errors.append(f"Line {idx}: unmatched '((' without '))'")

        # Check ${ ... } balance per line outside single quotes
        dq_no_sq = re.sub(r"'[^']*'", "", raw_ln)
        if dq_no_sq.count("${") > dq_no_sq.count("}"):
            errors.append(f"Line {idx}: unclosed '${{' parameter expansion")

        tokens = re.findall(r"(?<![A-Za-z0-9_$-])(if|fi|for|while|until|done|case|esac)(?![A-Za-z0-9_$-])", cleaned)
        for tok in tokens:
            if tok == "if":
                if_depth += 1
            elif tok == "fi":
                if_depth -= 1
                if if_depth < 0:
                    errors.append(f"Line {idx}: unexpected 'fi' without matching 'if'")
            elif tok in ("for", "while", "until"):
                loop_depth += 1
            elif tok == "done":
                loop_depth -= 1
                if loop_depth < 0:
                    errors.append(f"Line {idx}: unexpected 'done' without matching loop")
            elif tok == "case":
                case_depth += 1
            elif tok == "esac":
                case_depth -= 1
                if case_depth < 0:
                    errors.append(f"Line {idx}: unexpected 'esac' without matching 'case'")

    if if_depth != 0:
        errors.append(f"Unbalanced if/fi blocks (net depth={if_depth})")
    if loop_depth != 0:
        errors.append(f"Unbalanced loop/done blocks (net depth={loop_depth})")
    if case_depth != 0:
        errors.append(f"Unbalanced case/esac blocks (net depth={case_depth})")

    return {
        "name": name,
        "lines": len(lines),
        "bytes": len(script.encode("utf-8")),
        "pass": len(errors) == 0,
        "errors": errors,
    }


def probe_posix_bash() -> str | None:
    """Return path to a working POSIX bash binary if `bash -n -c true` succeeds cleanly."""
    cand = shutil.which("bash")
    if not cand:
        return None
    try:
        r = subprocess.run(
            [cand, "-n", "-c", "set -euo pipefail; echo ok"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=3,
        )
        if r.returncode == 0:
            return cand
    except Exception:
        return None
    return None


def main() -> int:
    report: Dict[str, Any] = {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "kit_files": [NOTEBOOK_PATH.name, README_PATH.name, Path(__file__).name],
        "checks": {},
    }
    failures: List[str] = []

    # -------------------------------------------------------------------------
    # CHECK 1: JSON & nbformat 4 Schema Validation
    # -------------------------------------------------------------------------
    if not NOTEBOOK_PATH.is_file():
        failures.append(f"Missing notebook: {NOTEBOOK_PATH.name}")
        report["overall_pass"] = False
        report["failures"] = failures
        OUT_JSON_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        return 1

    nb_raw = NOTEBOOK_PATH.read_text(encoding="utf-8")
    nb = json.loads(nb_raw)
    nb_errors: List[str] = []

    for req_key in ("nbformat", "nbformat_minor", "metadata", "cells"):
        if req_key not in nb:
            nb_errors.append(f"Missing top-level key: {req_key}")
    if nb.get("nbformat") != 4:
        nb_errors.append(f"Expected nbformat == 4, got {nb.get('nbformat')}")
    minor = nb.get("nbformat_minor")
    if not isinstance(minor, int) or not (0 <= minor <= 5):
        nb_errors.append(f"Invalid nbformat_minor: {minor}")

    meta = nb.get("metadata", {})
    for mk in ("colab", "kernelspec", "language_info"):
        if mk not in meta or not isinstance(meta[mk], dict):
            nb_errors.append(f"Missing or invalid metadata.{mk}")

    cells = nb.get("cells", [])
    if not isinstance(cells, list) or not cells:
        nb_errors.append("Notebook has no cells")

    seen_ids = set()
    code_cells: List[Dict[str, Any]] = []
    md_count = 0
    for idx, cell in enumerate(cells):
        ctype = cell.get("cell_type")
        cid = cell.get("id")
        if ctype not in ("markdown", "code"):
            nb_errors.append(f"Cell {idx}: invalid cell_type {ctype!r}")
        if not isinstance(cid, str) or not cid:
            nb_errors.append(f"Cell {idx}: missing nbformat 4.5 string id")
        elif cid in seen_ids:
            nb_errors.append(f"Cell {idx}: duplicate cell id {cid!r}")
        else:
            seen_ids.add(cid)
        if not isinstance(cell.get("metadata"), dict):
            nb_errors.append(f"Cell {idx}: metadata must be dict")
        src = cell.get("source")
        if not isinstance(src, list) or not all(isinstance(s, str) for s in src):
            nb_errors.append(f"Cell {idx}: source must be list[str]")
        if ctype == "code":
            if "execution_count" not in cell:
                nb_errors.append(f"Cell {idx}: code cell missing execution_count")
            if not isinstance(cell.get("outputs"), list):
                nb_errors.append(f"Cell {idx}: code cell missing outputs list")
            code_cells.append(cell)
        elif ctype == "markdown":
            md_count += 1

    expected_code_ids = [
        "cell1-env",
        "cell2-toolchains",
        "cell3-lean-verify",
        "cell4-rust-cdcl",
        "cell5-cuda-v13",
    ]
    actual_code_ids = [c.get("id") for c in code_cells]
    if actual_code_ids != expected_code_ids:
        nb_errors.append(f"Expected code cell IDs {expected_code_ids}, got {actual_code_ids}")

    report["checks"]["nbformat4_schema"] = {
        "pass": len(nb_errors) == 0,
        "nbformat": f"{nb.get('nbformat')}.{nb.get('nbformat_minor')}",
        "total_cells": len(cells),
        "markdown_cells": md_count,
        "code_cells": len(code_cells),
        "code_cell_ids": actual_code_ids,
        "notebook_bytes": NOTEBOOK_PATH.stat().st_size,
        "errors": nb_errors,
    }
    if nb_errors:
        failures.extend(nb_errors)

    # -------------------------------------------------------------------------
    # CHECK 2 & 3: Python AST + Embedded Bash Script Extraction & Syntax Check
    # -------------------------------------------------------------------------
    ast_results: List[Dict[str, Any]] = []
    bash_results: List[Dict[str, Any]] = []
    cell_sources: Dict[str, str] = {}
    extracted_bash: List[Tuple[str, str]] = []

    posix_bash = probe_posix_bash()

    for cell in code_cells:
        cid = str(cell.get("id"))
        src_text = "".join(cell.get("source", []))
        cell_sources[cid] = src_text
        try:
            tree = ast.parse(src_text, filename=f"{cid}.py")
            ast_results.append({"cell_id": cid, "lines": src_text.count("\n") + 1, "pass": True, "error": None})
            for node in ast.walk(tree):
                if isinstance(node, ast.Assign) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                    val = node.value.value
                    if val.startswith("#!/usr/bin/env bash"):
                        var_name = (
                            node.targets[0].id
                            if len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
                            else f"{cid}_bash"
                        )
                        extracted_bash.append((f"{cid}:{var_name}", val))
        except SyntaxError as exc:
            err = f"Python AST SyntaxError in {cid} line {exc.lineno}: {exc.msg}"
            ast_results.append({"cell_id": cid, "lines": src_text.count("\n") + 1, "pass": False, "error": err})
            failures.append(err)

    for bname, bsrc in extracted_bash:
        bres = check_bash_script_syntax(bname, bsrc)
        if posix_bash:
            p = subprocess.run([posix_bash, "-n"], input=bsrc, capture_output=True, text=True)
            bres["posix_bash_n_rc"] = p.returncode
            if p.returncode != 0:
                bres["pass"] = False
                bres["errors"].append(f"bash -n failed: {p.stderr.strip()}")
        bash_results.append(bres)
        if not bres["pass"]:
            failures.extend(f"[{bname}] {e}" for e in bres["errors"])

    if len(extracted_bash) < 6:
        failures.append(f"Expected >= 6 embedded bash scripts, found {len(extracted_bash)}")

    report["checks"]["python_ast"] = {
        "pass": all(r["pass"] for r in ast_results) and len(ast_results) == 5,
        "cells": ast_results,
    }
    report["checks"]["embedded_bash_syntax"] = {
        "pass": all(r["pass"] for r in bash_results) and len(bash_results) >= 6,
        "posix_bash_n_available": posix_bash is not None,
        "scripts_checked": len(bash_results),
        "scripts": bash_results,
    }

    # -------------------------------------------------------------------------
    # CHECK 4: Required 5-Cell Functional Coverage Check
    # -------------------------------------------------------------------------
    functional_specs = {
        "cell1-env": [
            "nvidia-smi",
            "/content/drive/MyDrive/CDD101_Colab_Results",
            "drive.mount",
            "latest_env_hardware_report.json",
        ],
        "cell2-toolchains": [
            "elan",
            "leanprover/lean4:v4.24.0",
            "rustup",
            "rustc",
            "4.24.0",
        ],
        "cell3-lean-verify": [
            "https://github.com/Flatency/s8s10-cdd101.git",
            "formalization",
            "lean_pkg",
            "xargs -P",
            "outLen",
            "rawForb",
            "latest_lean424_verify_report.json",
        ],
        "cell4-rust-cdcl": [
            "nfa4_cdcl_v8.rs",
            "nfa4_cdcl_v9.rs",
            "target-cpu=native",
            "1190",
            "1644",
            "--out-rup",
            "--out-sol-prefix",
            "verify_nfa4_solution",
            "latest_cdcl_colab_summary.json",
        ],
        "cell5-cuda-v13": [
            "engines/in4in_cuda_v13",
            "main.cu",
            "-arch=",
            "cuobjdump",
            "--bench-sprint63",
            "--bench-sprint65",
            "--bench-uni-tower2",
            "latest_cuda_v13_colab_summary.json",
        ],
    }
    func_missing: List[str] = []
    for cid, tokens in functional_specs.items():
        src = cell_sources.get(cid, "")
        for tok in tokens:
            if tok not in src:
                func_missing.append(f"{cid} missing required token: {tok!r}")

    report["checks"]["functional_coverage"] = {
        "pass": len(func_missing) == 0,
        "missing": func_missing,
    }
    if func_missing:
        failures.extend(func_missing)

    # -------------------------------------------------------------------------
    # CHECK 5: Zero Secrets & Zero Local Windows Paths Scan
    # -------------------------------------------------------------------------
    secret_pats = build_secret_patterns()
    win_pats = build_windows_path_patterns()
    hygiene_hits: List[Dict[str, Any]] = []

    scan_targets = [NOTEBOOK_PATH, README_PATH, Path(__file__)]
    for fp in scan_targets:
        if not fp.is_file():
            failures.append(f"Missing deliverable file: {fp.name}")
            continue
        txt = fp.read_text(encoding="utf-8")
        for pname, pat in secret_pats:
            for m in pat.finditer(txt):
                hygiene_hits.append(
                    {"file": fp.name, "kind": "secret", "rule": pname, "line": txt.count("\n", 0, m.start()) + 1}
                )
        for pname, pat in win_pats:
            for m in pat.finditer(txt):
                hygiene_hits.append(
                    {"file": fp.name, "kind": "windows_path", "rule": pname, "line": txt.count("\n", 0, m.start()) + 1}
                )

    report["checks"]["zero_secrets_and_zero_windows_paths"] = {
        "pass": len(hygiene_hits) == 0,
        "files_scanned": [p.name for p in scan_targets if p.is_file()],
        "hits": hygiene_hits,
    }
    if hygiene_hits:
        failures.append(f"Hygiene violations found: {hygiene_hits}")

    # -------------------------------------------------------------------------
    # CHECK 6: Exact s8s10-cdd101 Repository Path, Module & CLI Flag Parity
    # -------------------------------------------------------------------------
    repo_errors: List[str] = []
    repo_checks: Dict[str, Any] = {}

    req_repo_paths = [
        "formalization/lean4/lean_pkg",
        "formalization/lean4/TRACK_A_UNIFIED_MANIFEST.md",
        "engines/in4in_cuda_v13/main.cu",
    ]
    path_status = {}
    for rel in req_repo_paths:
        ok = (REPO_DIR / rel).exists()
        path_status[rel] = ok
        if not ok:
            repo_errors.append(f"Missing s8s10-cdd101 path: {rel}")

    verify_scripts = sorted(
        p.name for p in (REPO_DIR / "formalization" / "lean4").glob("verify_all_*.sh")
    )
    path_status["formalization/lean4/verify_all_*.sh"] = bool(verify_scripts)
    repo_checks["verify_scripts_found"] = verify_scripts
    if not verify_scripts:
        repo_errors.append("Missing formalization/lean4/verify_all_*.sh script")
    repo_checks["repo_paths"] = path_status

    lean_pkg_dir = REPO_DIR / "formalization" / "lean4" / "lean_pkg"
    lean_count = len(list(lean_pkg_dir.glob("*.lean"))) if lean_pkg_dir.is_dir() else 0
    repo_checks["lean_pkg_module_count"] = lean_count
    if lean_count < 354:
        repo_errors.append(f"Expected >= 354 .lean modules in lean_pkg, found {lean_count}")

    # Verify Sprint 66 7 modules listed in Cell 3 exist in lean_pkg
    sprint66_7 = [
        "Atlas25SideAClosure",
        "Atlas26SideBClosure",
        "Boss1SamePieceDiamondAnd1QCross",
        "CubicAndTopDownLCPOnlineOpNet",
        "FullLowDl0AndInductiveNBH1Grammar",
        "InductiveExactVirtualAndCausalComm",
        "UniversalKmCliffClosure",
    ]
    missing_s66 = [m for m in sprint66_7 if not (lean_pkg_dir / f"{m}.lean").is_file()]
    repo_checks["sprint66_7_present_in_lean_pkg"] = len(missing_s66) == 0
    if missing_s66:
        repo_errors.append(f"Sprint 66 modules missing from lean_pkg: {missing_s66}")

    # Verify Lean 4.24.0 toolchain string matches TRACK_A_UNIFIED_MANIFEST.md
    manifest_path = REPO_DIR / "formalization" / "lean4" / "TRACK_A_UNIFIED_MANIFEST.md"
    manifest_ok = (
        manifest_path.is_file()
        and "leanprover/lean4:v4.24.0" in manifest_path.read_text(encoding="utf-8")
    )
    repo_checks["lean_424_manifest_match"] = manifest_ok
    if not manifest_ok:
        repo_errors.append("leanprover/lean4:v4.24.0 not confirmed in TRACK_A_UNIFIED_MANIFEST.md")

    # Verify CUDA v13 CLI flags in Cell 5 match engines/in4in_cuda_v13/main.cu
    cuda_main = REPO_DIR / "engines" / "in4in_cuda_v13" / "main.cu"
    cuda_flags = ["--bench-sprint63", "--bench-sprint65", "--bench-uni-tower2"]
    cuda_txt = cuda_main.read_text(encoding="utf-8") if cuda_main.is_file() else ""
    missing_cuda_flags = [f for f in cuda_flags if f'"{f}"' not in cuda_txt]
    repo_checks["cuda_v13_cli_flags_verified"] = len(missing_cuda_flags) == 0
    if missing_cuda_flags:
        repo_errors.append(f"CUDA v13 flags missing from main.cu: {missing_cuda_flags}")

    # Verify Rust CDCL v8 CLI flags in Cell 4 match sprint_66 nfa4_cdcl_v8.rs
    cdcl_v8_path = SPRINT66_CDCL_DIR / "nfa4_cdcl_v8.rs"
    cdcl_flags = [
        "--input",
        "--portfolio",
        "--threads",
        "--per-stage-timeout",
        "--timeout",
        "--sound-only",
        "--sparse-phase",
        "--minimize-core",
        "--auto-safe-del",
        "--seed",
        "--out-sol-prefix",
        "--out-sol",
        "--out-core",
        "--out-rup",
        "--out-stats",
        "--lns-freeze-below",
        "--warm-start",
        "--w-range",
        "--frontier-bsearch",
        "--w-schedule",
    ]
    if cdcl_v8_path.is_file():
        cdcl_txt = cdcl_v8_path.read_text(encoding="utf-8")
        missing_cdcl_flags = [f for f in cdcl_flags if f'"{f}"' not in cdcl_txt]
        repo_checks["cdcl_v8_cli_flags_verified"] = len(missing_cdcl_flags) == 0
        if missing_cdcl_flags:
            repo_errors.append(f"CDCL flags missing from nfa4_cdcl_v8.rs: {missing_cdcl_flags}")
    else:
        repo_checks["cdcl_v8_cli_flags_verified"] = False
        repo_errors.append("Reference nfa4_cdcl_v8.rs not found in sprint_66")

    # Verify Cell 3 FORBIDDEN_16 exactly matches Sprint 66E audit FORBIDDEN list
    audit66_path = SPRINT66_CDCL_DIR / "nestl_window_and_atlas26_audit.py"
    if audit66_path.is_file():
        audit_ast = ast.parse(audit66_path.read_text(encoding="utf-8"))
        c3_ast = ast.parse(cell_sources.get("cell3-lean-verify", ""))
        audit_forb: List[str] = []
        c3_forb: List[str] = []
        for node in ast.walk(audit_ast):
            if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and node.targets[0].id == "FORBIDDEN":
                audit_forb = ast.literal_eval(node.value)
        for node in ast.walk(c3_ast):
            if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and node.targets[0].id == "FORBIDDEN_16":
                c3_forb = ast.literal_eval(node.value)
        forb_match = bool(audit_forb) and audit_forb == c3_forb
        repo_checks["rawForb_16_exact_parity"] = forb_match
        if not forb_match:
            repo_errors.append(f"FORBIDDEN_16 mismatch vs sprint_66 audit: {c3_forb} != {audit_forb}")

    report["checks"]["s8s10_cdd101_cross_references"] = {
        "pass": len(repo_errors) == 0,
        "details": repo_checks,
        "errors": repo_errors,
    }
    if repo_errors:
        failures.extend(repo_errors)

    # -------------------------------------------------------------------------
    # CHECK 7: README_COLAB.md Completeness
    # -------------------------------------------------------------------------
    readme_errors: List[str] = []
    if not README_PATH.is_file():
        readme_errors.append("Missing README_COLAB.md")
    else:
        rtxt = README_PATH.read_text(encoding="utf-8")
        for req_s in (
            'gdrive mutate upload',
            'application/vnd.google.colaboratory',
            'CDD101_Colab_Results',
            'cdd101_colab_lean424_and_cdcl_runner.ipynb',
            'validate_colab_kit.py',
            'gdrive readonly download',
        ):
            if req_s not in rtxt:
                readme_errors.append(f"README_COLAB.md missing required snippet: {req_s!r}")

    report["checks"]["readme_completeness"] = {
        "pass": len(readme_errors) == 0,
        "errors": readme_errors,
    }
    if readme_errors:
        failures.extend(readme_errors)

    # -------------------------------------------------------------------------
    # Final Verdict & Timing Gate (< 10s)
    # -------------------------------------------------------------------------
    elapsed_s = round(time.perf_counter() - T0, 4)
    report["elapsed_s"] = elapsed_s
    if elapsed_s >= 10.0:
        failures.append(f"Validation exceeded 10.0s cap: {elapsed_s}s")

    report["overall_pass"] = len(failures) == 0
    report["failure_count"] = len(failures)
    report["failures"] = failures

    OUT_JSON_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    status_lbl = "PASS" if report["overall_pass"] else "FAIL"
    print(f"=== CDD101 COLAB KIT VALIDATION: {status_lbl} ({elapsed_s:.4f}s < 10.0s) ===")
    print(f"  nbformat 4.5 schema : {report['checks']['nbformat4_schema']['pass']} ({len(code_cells)} code + {md_count} md cells)")
    print(f"  Python AST (5 cells): {report['checks']['python_ast']['pass']}")
    print(f"  Bash syntax ({len(bash_results)} scripts): {report['checks']['embedded_bash_syntax']['pass']}")
    print(f"  Zero secrets/WinPath: {report['checks']['zero_secrets_and_zero_windows_paths']['pass']}")
    print(f"  Repo parity (354m)  : {report['checks']['s8s10_cdd101_cross_references']['pass']} (lean_pkg={lean_count})")
    print(f"  README completeness : {report['checks']['readme_completeness']['pass']}")
    print(f"  Report saved -> {OUT_JSON_PATH.name}")
    if failures:
        for f in failures:
            print(f"  [ERROR] {f}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
