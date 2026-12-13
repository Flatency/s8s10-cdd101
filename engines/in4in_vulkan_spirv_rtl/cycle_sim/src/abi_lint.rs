//! Static SystemVerilog IEEE 1800-2017 Synthesizability Linter & 3-Way ABI Parity Auditor
//! (`Rust #[repr(C)]` <-> `Vulkan GLSL 460 std430` <-> `SystemVerilog packed structs`).

use std::fs;
use std::path::Path;

#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct NodeSlab {
    pub tag_flags: u32,
    pub ports: [u32; 3],
    pub bk_handle: u32,
    pub aux: u32,
    pub aux2: u32,
    pub meta: u32,
}

#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct AbaPtr {
    pub slot_idx: u32,
    pub aba_tag: u32,
}

#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct CtlMsg {
    pub op_flags: u32,
    pub wait_slot: u32,
    pub arg0_rope: u32,
    pub arg1_rope: u32,
    pub epoch_seq: u32,
    pub src_lane: u32,
    pub aux0: u32,
    pub aux1: u32,
}

#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct L1RopeSlot {
    pub kind_depth: u32,
    pub left_idx: u32,
    pub right_idx: u32,
    pub m_or_d: i32,
    pub k_or_exp_lo: u32,
    pub exp_hi_or_unf: u32,
    pub lo: i32,
    pub ts: i32,
    pub sh: i32,
    pub rc: u32,
    pub shortcut_idx: u32,
    pub base_pt_idx: u32,
    pub memo_head: u32,
    pub memo_bucket: u32,
    pub hash: u64,
}

#[derive(Debug)]
pub struct SvFileAudit {
    pub file: String,
    pub lines: usize,
    pub modules_or_pkgs: usize,
    pub always_ff_cnt: usize,
    pub always_comb_cnt: usize,
    pub sva_assert_cnt: usize,
    pub balanced_delims: bool,
    pub synthesizable_clean: bool,
    pub issues: Vec<String>,
}

#[derive(Debug)]
pub struct AbiAuditReport {
    pub rust_sizes_ok: bool,
    pub sv_packed_bits_ok: bool,
    pub glsl_structs_ok: bool,
    pub node_slab_bits: usize,
    pub aba_ptr_bits: usize,
    pub ctl_msg_bits: usize,
    pub sv_files: Vec<SvFileAudit>,
}

fn strip_line_comment(line: &str) -> &str {
    match line.find("//") {
        Some(idx) => &line[..idx],
        None => line,
    }
}

fn count_word(text: &str, word: &str) -> usize {
    let mut cnt = 0usize;
    let bytes = text.as_bytes();
    let wb = word.as_bytes();
    if wb.is_empty() || bytes.len() < wb.len() {
        return 0;
    }
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut i = 0;
    while i + wb.len() <= bytes.len() {
        if &bytes[i..i + wb.len()] == wb {
            let left_ok = i == 0 || !is_id(bytes[i - 1]);
            let right_ok = i + wb.len() == bytes.len() || !is_id(bytes[i + wb.len()]);
            if left_ok && right_ok {
                cnt += 1;
                i += wb.len();
                continue;
            }
        }
        i += 1;
    }
    cnt
}

fn parse_sv_packed_struct_bits(src: &str, struct_name: &str) -> Option<usize> {
    let mut in_struct = false;
    let mut bits = 0usize;
    for raw_line in src.lines() {
        let line = strip_line_comment(raw_line).trim();
        if line.starts_with("typedef struct packed") {
            in_struct = true;
            bits = 0;
            continue;
        }
        if in_struct {
            if line.starts_with('}') {
                if line.contains(struct_name) {
                    return Some(bits);
                }
                in_struct = false;
                bits = 0;
                continue;
            }
            if line.starts_with("logic") {
                if let (Some(lb), Some(rb)) = (line.find('['), line.find(']')) {
                    let range = &line[lb + 1..rb];
                    if let Some(colon) = range.find(':') {
                        let hi: usize = range[..colon].trim().parse().ok()?;
                        let lo: usize = range[colon + 1..].trim().parse().ok()?;
                        bits += hi - lo + 1;
                    }
                } else {
                    bits += 1;
                }
            }
        }
    }
    None
}

fn audit_sv_file(path: &Path) -> SvFileAudit {
    let fname = path.file_name().unwrap().to_string_lossy().to_string();
    let src = fs::read_to_string(path).expect("failed to read SV file");
    let mut issues = Vec::new();
    let mut always_ff_cnt = 0usize;
    let mut always_comb_cnt = 0usize;
    let mut sva_assert_cnt = 0usize;
    let mut in_ifndef_synth = false;

    let mut paren = 0i32;
    let mut brace = 0i32;
    let mut brack = 0i32;
    let mut mod_open = 0i32;
    let mut pkg_open = 0i32;
    let mut begin_open = 0i32;
    let mut case_open = 0i32;
    let mut fn_open = 0i32;
    let mut gen_open = 0i32;
    let mut modules_or_pkgs = 0usize;

    for (lno, raw) in src.lines().enumerate() {
        let trim = raw.trim();
        if trim.starts_with("`ifndef SYNTHESIS") {
            in_ifndef_synth = true;
            continue;
        }
        if trim.starts_with("`endif") && in_ifndef_synth {
            in_ifndef_synth = false;
            continue;
        }
        let code = strip_line_comment(raw);
        for ch in code.chars() {
            match ch {
                '(' => paren += 1,
                ')' => paren -= 1,
                '{' => brace += 1,
                '}' => brace -= 1,
                '[' => brack += 1,
                ']' => brack -= 1,
                _ => {}
            }
        }

        let m_s = count_word(code, "module");
        let m_e = count_word(code, "endmodule");
        let p_s = count_word(code, "package");
        let p_e = count_word(code, "endpackage");
        modules_or_pkgs += m_s + p_s;
        mod_open += (m_s as i32) - (m_e as i32);
        pkg_open += (p_s as i32) - (p_e as i32);
        begin_open += (count_word(code, "begin") as i32) - (count_word(code, "end") as i32);
        case_open += (count_word(code, "case") as i32) - (count_word(code, "endcase") as i32);
        fn_open += (count_word(code, "function") as i32) - (count_word(code, "endfunction") as i32);
        gen_open += (count_word(code, "generate") as i32) - (count_word(code, "endgenerate") as i32);

        always_ff_cnt += count_word(code, "always_ff");
        always_comb_cnt += count_word(code, "always_comb");
        if code.contains("assert property") {
            sva_assert_cnt += 1;
        }

        // Strict synthesizability checks outside `ifndef SYNTHESIS
        if !in_ifndef_synth {
            if count_word(code, "initial") > 0 {
                issues.push(format!("{}:{}: unsynthesizable `initial` block", fname, lno + 1));
            }
            if count_word(code, "real") > 0 || count_word(code, "shortreal") > 0 {
                issues.push(format!("{}:{}: unsynthesizable floating-point type", fname, lno + 1));
            }
            if code.contains("$display") || code.contains("$finish") || code.contains("$stop") {
                issues.push(format!("{}:{}: unsynthesizable system task in RTL", fname, lno + 1));
            }
            // Reject `#<digit>` timing delays (allow parameter `#(`)
            let bytes = code.as_bytes();
            for i in 0..bytes.len().saturating_sub(1) {
                if bytes[i] == b'#' && bytes[i + 1].is_ascii_digit() {
                    issues.push(format!("{}:{}: unsynthesizable `#delay` in RTL", fname, lno + 1));
                }
            }
        }
    }

    let balanced_delims = paren == 0
        && brace == 0
        && brack == 0
        && mod_open == 0
        && pkg_open == 0
        && begin_open == 0
        && case_open == 0
        && fn_open == 0
        && gen_open == 0;
    if !balanced_delims {
        issues.push(format!(
            "{}: unbalanced delimiters (p={},b={},k={},mod={},pkg={},beg={},case={},fn={},gen={})",
            fname, paren, brace, brack, mod_open, pkg_open, begin_open, case_open, fn_open, gen_open
        ));
    }

    let synthesizable_clean = issues.is_empty();
    SvFileAudit {
        file: fname,
        lines: src.lines().count(),
        modules_or_pkgs,
        always_ff_cnt,
        always_comb_cnt,
        sva_assert_cnt,
        balanced_delims,
        synthesizable_clean,
        issues,
    }
}

pub fn run_full_abi_and_sv_audit(root: &Path) -> AbiAuditReport {
    // 1. Exact Rust #[repr(C)] sizes & field offsets
    let rust_sizes_ok = std::mem::size_of::<NodeSlab>() == 32
        && std::mem::size_of::<AbaPtr>() == 8
        && std::mem::size_of::<CtlMsg>() == 32
        && std::mem::size_of::<L1RopeSlot>() == 64
        && core::mem::offset_of!(NodeSlab, ports) == 4
        && core::mem::offset_of!(NodeSlab, bk_handle) == 16
        && core::mem::offset_of!(NodeSlab, meta) == 28
        && core::mem::offset_of!(CtlMsg, epoch_seq) == 16
        && core::mem::offset_of!(L1RopeSlot, rc) == 36
        && core::mem::offset_of!(L1RopeSlot, hash) == 56;

    // 2. Audit all 5 SystemVerilog files
    let sv_dir = root.join("rtl_sv");
    let sv_names = [
        "in4in_pkg.sv",
        "in4in_l0_pe.sv",
        "in4in_ctl_memo_cam.sv",
        "in4in_ctl_era_freelist.sv",
        "in4in_top.sv",
    ];
    let mut sv_files = Vec::new();
    for name in &sv_names {
        sv_files.push(audit_sv_file(&sv_dir.join(name)));
    }

    let pkg_src = fs::read_to_string(sv_dir.join("in4in_pkg.sv")).expect("read in4in_pkg.sv");
    let node_slab_bits = parse_sv_packed_struct_bits(&pkg_src, "node_slab_t").unwrap_or(0);
    let aba_ptr_bits = parse_sv_packed_struct_bits(&pkg_src, "aba_ptr_t").unwrap_or(0);
    let ctl_msg_bits = parse_sv_packed_struct_bits(&pkg_src, "ctl_msg_t").unwrap_or(0);
    let sv_packed_bits_ok = node_slab_bits == 256 && aba_ptr_bits == 64 && ctl_msg_bits == 256;

    // 3. Cross-check Vulkan GLSL 460 struct declarations & pragma
    let vk_dir = root.join("vulkan_spirv");
    let l0_glsl = fs::read_to_string(vk_dir.join("l0_rule_bucket_reduce.comp")).unwrap_or_default();
    let io_glsl = fs::read_to_string(vk_dir.join("ctl_io_warp_agg_ring.comp")).unwrap_or_default();
    let l1_glsl = fs::read_to_string(vk_dir.join("l1_pure_fplus_oracle.comp")).unwrap_or_default();
    let glsl_structs_ok = l0_glsl.contains("struct L0Slot {")
        && l0_glsl.contains("#pragma use_vulkan_memory_model")
        && io_glsl.contains("struct IOMsg {")
        && io_glsl.contains("#pragma use_vulkan_memory_model")
        && l1_glsl.contains("struct L1RopeSlot {")
        && l1_glsl.contains("#pragma use_vulkan_memory_model");

    AbiAuditReport {
        rust_sizes_ok,
        sv_packed_bits_ok,
        glsl_structs_ok,
        node_slab_bits,
        aba_ptr_bits,
        ctl_msg_bits,
        sv_files,
    }
}
