"""Schedule-Locked Pure-F+ BK Trace Format (`bk_trace_format.py`).

Defines the exact, backend-agnostic BK operation trace format requested in the
external peer review (§11) to eliminate scheduler drift across fundamentally
different bookkeeping data structures.

Every trace records a strictly deterministic sequence of Pure-F+ BK operations:
  - `NEW_BSHIFT` : `(OP_NEW_BSHIFT, dst, m, k, towards_b, step_u)`
  - `COMPOSE`    : `(OP_COMPOSE, dst, a, b, step_u)`
  - `INVERSE`    : `(OP_INVERSE, dst, a, step_u)`
  - `LIFT`       : `(OP_LIFT, dst, a, d, step_u)`
  - `POW`        : `(OP_POW, dst, a, exp, step_u)`
  - `QUERY`      : `(OP_QUERY, qkind, a, b, step_u, expected_bool)`
      * `qkind == Q_BETA_SLOT0`: returns `slot(g_a(0, eps)) == 0` (`b == 0`)
      * `qkind == Q_DUP_EQ`    : returns `g_a(0, eps) == g_b(0, eps)`
  - `DROP`       : `(OP_DROP, obj_id, step_u)`
      * Emitted at the exact moment all net-external references (wires & dup
        cells) to `obj_id` reach zero, giving every backend exact ownership/RC
        and liveness semantics.

Handle ID `0` is permanently reserved for the identity element `ID ∈ F^+`.
All newly created handles have strictly increasing positive integer IDs.
"""
from __future__ import annotations

import gzip
import json
from dataclasses import dataclass, field
from typing import Any, Dict, List, Tuple

# Compact integer/string opcode constants
OP_NEW_BSHIFT = "NEW_BSHIFT"
OP_COMPOSE = "COMPOSE"
OP_INVERSE = "INVERSE"
OP_LIFT = "LIFT"
OP_POW = "POW"
OP_QUERY = "QUERY"
OP_DROP = "DROP"

Q_BETA_SLOT0 = "beta_slot0"
Q_DUP_EQ = "dup_eq"

ID_HANDLE = 0

TraceOp = Tuple[Any, ...]


def word_cost(x: int) -> int:
    """Explicit O(log N)-bit Word-RAM read cost in 64-bit machine words.

    Never hides BigInt costs: any integer with bit-length > 64 pays
    `ceil(bit_length / 64)` machine-word reads!
    """
    bl = abs(x).bit_length()
    return 1 if bl <= 64 else (bl + 63) // 64


@dataclass
class BKTrace:
    """Schedule-locked Pure-F+ BK operation trace with ground-truth decisions."""

    name: str
    family: str
    param: str
    schedule: str
    placement: str
    root_demand: str
    u_commits: int
    halted: bool
    beta_commits: int
    dup_ann: int
    dup_comm: int
    dup_app: int
    dup_lam: int
    dup_lapp: int
    era_commits: int
    max_handle_id: int
    peak_live_handles: int
    ops: List[TraceOp] = field(default_factory=list)
    meta: Dict[str, Any] = field(default_factory=dict)

    def op_counts(self) -> Dict[str, int]:
        counts: Dict[str, int] = {
            OP_NEW_BSHIFT: 0,
            OP_COMPOSE: 0,
            OP_INVERSE: 0,
            OP_LIFT: 0,
            OP_POW: 0,
            OP_QUERY: 0,
            OP_DROP: 0,
        }
        q_beta = 0
        q_dup = 0
        for op in self.ops:
            k = op[0]
            counts[k] = counts.get(k, 0) + 1
            if k == OP_QUERY:
                if op[1] == Q_BETA_SLOT0:
                    q_beta += 1
                else:
                    q_dup += 1
        counts["QUERY_BETA"] = q_beta
        counts["QUERY_DUP"] = q_dup
        counts["TOTAL_OPS"] = len(self.ops)
        return counts

    def header_dict(self) -> Dict[str, Any]:
        return {
            "name": self.name,
            "family": self.family,
            "param": self.param,
            "schedule": self.schedule,
            "placement": self.placement,
            "root_demand": self.root_demand,
            "u_commits": self.u_commits,
            "halted": self.halted,
            "beta_commits": self.beta_commits,
            "dup_ann": self.dup_ann,
            "dup_comm": self.dup_comm,
            "dup_app": self.dup_app,
            "dup_lam": self.dup_lam,
            "dup_lapp": self.dup_lapp,
            "era_commits": self.era_commits,
            "max_handle_id": self.max_handle_id,
            "peak_live_handles": self.peak_live_handles,
            "op_counts": self.op_counts(),
            "meta": self.meta,
        }


def save_trace_gz(trace: BKTrace, path: str) -> None:
    """Serialize a BKTrace to compact gzipped JSONL (line 1 = header, lines 2.. = ops)."""
    with gzip.open(path, "wt", encoding="utf-8", compresslevel=4) as f:
        f.write(json.dumps(trace.header_dict(), separators=(",", ":")) + "\n")
        for op in trace.ops:
            f.write(json.dumps(op, separators=(",", ":")) + "\n")


def load_trace_gz(path: str) -> BKTrace:
    """Deserialize a BKTrace from gzipped JSONL."""
    with gzip.open(path, "rt", encoding="utf-8") as f:
        hdr = json.loads(f.readline())
        ops: List[TraceOp] = [tuple(json.loads(line)) for line in f if line.strip()]
    return BKTrace(
        name=hdr["name"],
        family=hdr["family"],
        param=hdr["param"],
        schedule=hdr["schedule"],
        placement=hdr["placement"],
        root_demand=hdr["root_demand"],
        u_commits=hdr["u_commits"],
        halted=hdr["halted"],
        beta_commits=hdr["beta_commits"],
        dup_ann=hdr["dup_ann"],
        dup_comm=hdr["dup_comm"],
        dup_app=hdr["dup_app"],
        dup_lam=hdr["dup_lam"],
        dup_lapp=hdr["dup_lapp"],
        era_commits=hdr["era_commits"],
        max_handle_id=hdr["max_handle_id"],
        peak_live_handles=hdr["peak_live_handles"],
        ops=ops,
        meta=hdr.get("meta", {}),
    )
