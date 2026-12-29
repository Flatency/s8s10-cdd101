# Candidate 101 (`s8s10-cdd101`) — Google Colab Cloud Lean `4.24.0`, Rust CDCL & CUDA `v13` Runner Kit

This directory contains a zero-secret, locally validated Google Colab kit for offloading heavy Candidate 101 compute workloads—parallel Lean `4.24.0` cold-compiles (up to all `354` modules), multi-core Rust CDCL portfolio searches (`NestL_k5_d6_e2` over `W ∈ [1,190, 1,644]`), and cloud CUDA GPU parity runs (`engines/in4in_cuda_v13/main.cu`)—so local workstations do not bottleneck under concurrent agent workloads.

## Deliverables

| File | Purpose |
|---|---|
| `cdd101_colab_lean424_and_cdcl_runner.ipynb` | Ready-to-run `nbformat 4.5` Colab workbook with 5 modular cells + Colab form parameters (`#@param`). |
| `validate_colab_kit.py` | Local `< 10s` validator checking JSON/`nbformat 4` schema, Python ASTs, embedded bash syntax, zero secrets/Windows paths, and exact `s8s10-cdd101` path/flag parity. |
| `colab_kit_validation.json` | Machine-generated validation report produced by `python validate_colab_kit.py`. |
| `README_COLAB.md` | Upload, staging, execution, and Google Drive output collection instructions (this file). |

---

## 1. Validate Locally Before Uploading

Run the self-contained validator from the repository workspace:

```bash
python sprint_67/20_colab_lean_cdcl_runner_setup/validate_colab_kit.py
```

Expected result: `EXIT=0` in `< 1s`, emitting `colab_kit_validation.json` with `"overall_pass": true`.

---

## 2. Open the Notebook in Google Colab

### Option A — Upload Directly to Google Drive via `gdrive` CLI (Recommended)

Upload `cdd101_colab_lean424_and_cdcl_runner.ipynb` with the native Colab MIME type so double-clicking it in Google Drive opens Google Colab directly:

```bash
# 1. (Optional) Create or locate a destination folder on Google Drive
gdrive readonly ls
gdrive mutate mkdir "CDD101_Colab_Results"

# 2. Upload the notebook as a native Google Colaboratory file
gdrive mutate upload sprint_67/20_colab_lean_cdcl_runner_setup/cdd101_colab_lean424_and_cdcl_runner.ipynb \
  --mime-type "application/vnd.google.colaboratory" \
  --parent <FOLDER_ID>

# 3. Print its shareable Google Drive / Colab URL
gdrive readonly url <UPLOADED_FILE_ID>
```

### Option B — Direct Upload Inside Google Colab UI

1. Navigate to [https://colab.research.google.com/](https://colab.research.google.com/).
2. Choose **File → Upload notebook** and select `cdd101_colab_lean424_and_cdcl_runner.ipynb`.
3. Select a runtime via **Runtime → Change runtime type**:
   - **High-RAM CPU** (or **L4 / A100 GPU**): best for parallel Lean `4.24.0` cold-compiles (Cell 3) and high-core Rust CDCL portfolios (Cell 4).
   - **T4 (`sm_75`), A100 (`sm_80`), L4 (`sm_89`), or H100 (`sm_90`) GPU**: required for `in4in_cuda_v13` (Cell 5).

---

## 3. Optional Input Staging on Google Drive (`CDD101_Colab_Results/inputs/`)

Cell 1 mounts Google Drive and creates `/content/drive/MyDrive/CDD101_Colab_Results/{env,lean,cdcl,cuda,inputs}`. You can stage optional files that are not yet pushed to `Flatency/s8s10-cdd101` inside `CDD101_Colab_Results/inputs/`:

| Target Cell | Optional Files to Stage in `CDD101_Colab_Results/inputs/` | Notes |
|---|---|---|
| **Cell 3 (Lean `4.24.0`)** | `lean_overlay/*.lean` | Any local draft `.lean` modules (e.g., Sprint 66/67 drafts) automatically overlay `formalization/lean4/lean_pkg/` before compilation. |
| **Cell 4 (Rust CDCL)** | `nfa4_cdcl_v8.rs` (or `nfa4_cdcl_v9.rs`), `nestl_k5_d6_e2.txt`, and optional `nestl_nfa4_W1189.json` | Cell 4 auto-discovers these files in `inputs/` (or prompts `files.upload()` when `PROMPT_UPLOAD_IF_MISSING = True`). |
| **Cell 5 (CUDA `v13`)** | `in4in_cuda_v13/` (if not yet pushed to `Flatency/s8s10-cdd101`), `tests` (for 50/50 `uni_tower2` parity), and `tests_eal` (for full suite) | Group I (`--bench-sprint63`) and Group J (`--bench-sprint65`) are 100% self-contained in `main.cu` and need zero external test files! |

Upload inputs with `gdrive` if desired:

```bash
gdrive mutate upload sprint_66/05_nestl_window_and_atlas26/nfa4_cdcl_v8.rs --parent <INPUTS_FOLDER_ID>
```

---

## 4. Cell-by-Cell Runbook

1. **Cell 1 — Hardware Detection & Drive Mount**:
   - Inspects CPU cores, RAM, `/content` disk headroom, and GPU (`nvidia-smi`).
   - Mounts `/content/drive` (when `MOUNT_GDRIVE = True`) and saves `env/latest_env_hardware_report.json`.
2. **Cell 2 — One-Click Lean `4.24.0` + Rust Install (~60s)**:
   - Installs `elan` + `leanprover/lean4:v4.24.0` (exact match to `s8s10-cdd101`) and `rustup`/`rustc` under `/content/.elan`, `/content/.rustup`, and `/content/.cargo`.
   - Verifies exact `4.24.0` version match and saves `env/toolchain_versions.json`.
3. **Cell 3 — Clone/Sync `Flatency/s8s10-cdd101` & Parallel Lean `4.24.0` Verifier**:
   - Clones/updates `https://github.com/Flatency/s8s10-cdd101.git`.
   - Runs strict 16-token `rawForb` scanning on every target `.lean` file.
   - Automatically builds topological dependency waves (so local `import` modules never race under `xargs -P $(nproc)`!) and enforces the strict **`EXIT=0 | outLen=0`** gate per module.
   - Supports `MODULE_SELECTION = "all_standalone"` (all self-contained core modules), `"sprint66_7"`, `"custom_csv"`, or `"all_including_upstream"` (when `S8S10_UPSTREAM_LIB` is provided for the 29 `S8S10.*` bridge/lamping modules).
   - Exports `lean/latest_lean424_verify_report.json` with per-module timings, `.olean` sizes, `rawForb` counts, and effective parallel speedup.
4. **Cell 4 — Cloud Rust CDCL Portfolio (`NestL_k5_d6_e2` `W ∈ [1,190, 1,644]`)**:
   - Compiles `nfa4_cdcl_v8.rs` / `v9.rs` with `rustc --edition 2021 -O -C target-cpu=native`.
   - Supports `--w-range` (default `W_LO = 1190`, `W_HI = 1644`, `W_STEP = 16`), `--frontier-bsearch`, `--w-schedule`, `single_shot`, and `multi_seed_basin_jump` (parallel multi-seed basin-jump shards with a dedicated `--sound-only 1` RUP worker).
   - Independently verifies every emitted `SAT` witness JSON (`0` pos/neg errors) and validates `.rup` `UNSAT` proof headers + empty-clause terminators, writing `cdcl/latest_cdcl_colab_summary.json`.
5. **Cell 5 — Cloud CUDA GPU Runner (`engines/in4in_cuda_v13`)**:
   - Auto-detects GPU compute capability (`T4` `sm_75`, `A100` `sm_80`, `L4` `sm_89`, `H100` `sm_90`), compiles `main.cu` with `-O3 -std=c++17 -arch=sm_XX --expt-relaxed-constexpr`, verifies `cuobjdump --dump-resource-usage` (`LOCAL: 0` gate), runs Group I (`--bench-sprint63`), Group J (`--bench-sprint65`), and optional `uni_tower2` 50/50 (`--bench-uni-tower2`), and exports `cuda/latest_cuda_v13_colab_summary.json` + raw `v13_cuda_bench_results_*.json`.

---

## 5. Collecting JSON Outputs Back to Your Local Machine

Once Colab cells finish, all structured reports are persisted inside Google Drive under `CDD101_Colab_Results/`:

```text
CDD101_Colab_Results/
├── env/
│   ├── latest_env_hardware_report.json
│   └── toolchain_versions.json
├── lean/
│   └── latest_lean424_verify_report.json
├── cdcl/
│   ├── latest_cdcl_colab_summary.json
│   └── run_<mode>_<utc_ts>/
│       ├── sat_witness_W*.json
│       ├── unsat_proof_W*.rup
│       ├── unsat_core.txt
│       └── solver_stats.json
└── cuda/
    ├── latest_cuda_v13_colab_summary.json
    └── v13_cuda_bench_results_<arch>_<utc_ts>.json
```

Fetch any result file locally with read-only `gdrive` commands:

```bash
# Browse the output folder tree
gdrive readonly search --name-contains "CDD101_Colab_Results"
gdrive readonly tree <CDD101_COLAB_RESULTS_FOLDER_ID>

# Download individual JSON reports or SAT/RUP artifacts
gdrive readonly download <FILE_ID> --out ./latest_lean424_verify_report.json
gdrive readonly download <CDCL_SUMMARY_FILE_ID> --out ./latest_cdcl_colab_summary.json
gdrive readonly download <CUDA_SUMMARY_FILE_ID> --out ./latest_cuda_v13_colab_summary.json
```

---

## 6. Security & Isolation Guarantees

- **Zero Secrets:** Zero API tokens, OAuth credentials, SSH keys, or personal paths exist anywhere in this kit.
- **Anonymous Public GitHub Read:** Cell 3 clones `https://github.com/Flatency/s8s10-cdd101.git` read-only over HTTPS.
- **Isolated `/content` Builds:** All Lean `.olean` outputs, Rust binaries, and CUDA builds stay under `/content/lean_verify_work`, `/content/cdcl_work`, and `/content/cuda_v13_build`; only final reports and verified witnesses/proofs are written to Google Drive.
