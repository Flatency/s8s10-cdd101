//! Quantitative FPGA (AMD/Xilinx Alveo U280 UltraScale+) & ASIC (TSMC 5nm FinFET)
//! Area, SRAM/BRAM Bit-Budget, Frequency (`f_max`), Throughput (GIPS), and Energy
//! Efficiency (`GIPS/W`) Modeler for `IN4IN-HW-RTL`.
//!
//! All hardware projections are explicitly tagged `[模型]`; measured CPU/GPU baselines
//! are explicitly tagged `[实测]` / `[实测-Vulkan-RTX4080]` / `[实测-CUDA-RTX4080]`.

#[derive(Clone, Debug)]
pub struct HardwareTargetEstimate {
    pub label: String,
    pub epistemic_tag: &'static str,
    pub n_pe: usize,
    pub slab_cap_slots: usize,
    pub cam_entries: usize,
    pub lut_or_kgates: String,
    pub ff_count: usize,
    pub bram_or_sram_kb: f64,
    pub est_fmax_mhz: f64,
    pub peak_gips: f64,
    pub sustained_gips: f64,
    pub est_power_w: f64,
    pub gips_per_watt: f64,
    pub notes: String,
}

pub fn build_fpga_asic_models(
    sim_ipc_8pe_omega: f64,
    sim_ipc_16pe_parallel: f64,
    vulkan_rtx4080_omega_gips: f64,
) -> Vec<HardwareTargetEstimate> {
    // -------------------------------------------------------------------------
    // Per-module microarchitectural bit-budget & LUT/Gate breakdown (`[模型]`):
    //   - `in4in_l0_pe` (2-stage 256-bit rewrite PE, 10 S8S10 tags, 4x writeback):
    //       FPGA UltraScale+: ~1,850 LUT6 + ~1,420 FF per PE
    //       ASIC TSMC 5nm:    ~18.5 kGE (NAND2-equiv) + ~1,420 FF per PE
    //   - `in4in_ctl_era_freelist` (128B bump + ABA 64b head + 128-entry ring):
    //       FPGA: ~680 LUT6 + ~540 FF + 1x BRAM36 (4.5 KB)
    //       ASIC: ~7.2 kGE + 6 KB SRAM
    //   - `in4in_ctl_memo_cam` (4-way banked CAM, 180b/entry = valid+tomb+64b hash+64b key+32b idx+16b RC):
    //       1,024 entries (256 sets x 4 ways) = 23.04 KB; 16,384 entries = 368.64 KB
    //       4-way parallel comparator logic: ~1,120 LUT6 / ~11.5 kGE per tile bank
    //   - `node_slab_t` banked SRAM: 32B/slot (256-bit wide banks)
    //       65,536 slots = 2,048 KB (2 MB = 7x URAM288 on Alveo U280!)
    //       262,144 slots = 8,192 KB (8 MB on-die SRAM in 5nm ASIC)
    //   - N_PE x N_BANKS 256-bit crossbar + Vyukov `req_ring`/`ack_ring`:
    //       8x8 crossbar:  ~6,400 LUT6 / ~42 kGE
    //       16x16 crossbar: ~21,500 LUT6 / ~145 kGE
    // -------------------------------------------------------------------------

    let mut out = Vec::new();

    // 1. FPGA Prototype: Alveo U280 (8-PE Tile, 64K L0 slots = 2 MB URAM + 16K CAM = 369 KB BRAM)
    {
        let n_pe = 8usize;
        let luts = n_pe * 1850 + 680 + 1120 + 6400 + 2400; // ~25,400 LUT6 (1.95% of U280 1.3M LUTs!)
        let ffs = n_pe * 1420 + 540 + 960 + 3800; // ~16,660 FF
        let slab_kb = (65536.0 * 32.0) / 1024.0; // 2048 KB
        let cam_kb = (16384.0 * 24.0) / 1024.0; // 384 KB (192b padded entry)
        let ring_kb = (1024.0 * 32.0 * 2.0) / 1024.0; // 64 KB req+ack
        let sram_kb = slab_kb + cam_kb + ring_kb;
        let fmax = 350.0; // MHz (conservative 2-stage UltraScale+ URAM+crossbar closure)
        let peak_gips = (n_pe as f64) * fmax / 1000.0; // 2.80 GIPS
        // Multi-net / wide-net sustained IPC scaled by measured 8-PE utilization
        let eff_ipc = (sim_ipc_8pe_omega * 4.0).min(n_pe as f64 * 0.72);
        let sust_gips = eff_ipc * fmax / 1000.0;
        let power_w = 18.5; // Single 8-PE tile + URAM/BRAM dynamic + static slice
        out.push(HardwareTargetEstimate {
            label: "FPGA Alveo U280 (1x 8-PE Tile)".into(),
            epistemic_tag: "[模型]",
            n_pe,
            slab_cap_slots: 65_536,
            cam_entries: 16_384,
            lut_or_kgates: format!("{} LUT6 (1.95% U280)", luts),
            ff_count: ffs,
            bram_or_sram_kb: sram_kb,
            est_fmax_mhz: fmax,
            peak_gips,
            sustained_gips: sust_gips,
            est_power_w: power_w,
            gips_per_watt: sust_gips / power_w,
            notes: "8x URAM288 (2MB slab) + 108x BRAM36 (CAM+rings); 2-stage 350 MHz closure".into(),
        });
    }

    // 2. FPGA Full-Chip: Alveo U280 (8 Independent Tiles = 64 PEs, 16 MB URAM + HBM2 spill)
    {
        let tiles = 8usize;
        let n_pe = tiles * 8; // 64 PEs
        let luts = tiles * 25_400 + 32_000; // ~235,200 LUT6 (18.0% of U280)
        let ffs = tiles * 16_660 + 24_000;
        let sram_kb = tiles as f64 * (2048.0 + 384.0 + 64.0); // 19.97 MB on-chip URAM/BRAM
        let fmax = 300.0; // MHz (multi-SLR routing margin)
        let peak_gips = (n_pe as f64) * fmax / 1000.0; // 19.20 GIPS
        let sust_gips = peak_gips * 0.68; // 68% crossbar+bucket sustained efficiency
        let power_w = 65.0; // Full U280 FPGA active power
        out.push(HardwareTargetEstimate {
            label: "FPGA Alveo U280 (8 Tiles = 64 PEs)".into(),
            epistemic_tag: "[模型]",
            n_pe,
            slab_cap_slots: 524_288,
            cam_entries: 131_072,
            lut_or_kgates: format!("{} LUT6 (18.0% U280)", luts),
            ff_count: ffs,
            bram_or_sram_kb: sram_kb,
            est_fmax_mhz: fmax,
            peak_gips,
            sustained_gips: sust_gips,
            est_power_w: power_w,
            gips_per_watt: sust_gips / power_w,
            notes: "64x URAM288 (16MB on-chip) + HBM2 460 GB/s spill; 8 independent tiles".into(),
        });
    }

    // 3. ASIC Edge Core: TSMC 5nm FinFET (16-PE Single Cluster, 8 MB SRAM)
    {
        let n_pe = 16usize;
        let kgates = (n_pe as f64) * 18.5 + 145.0 + 7.2 + 23.0 + 35.0; // ~506 kGE (~0.18 mm^2 logic!)
        let ffs = n_pe * 1420 + 6200;
        let sram_kb = 8192.0 + 768.0 + 128.0; // 9.09 MB on-die 6T SRAM (~4.3 mm^2 in 5nm)
        let fmax = 1800.0; // 1.8 GHz 2-stage SRAM-pipelined 5nm closure
        let peak_gips = (n_pe as f64) * fmax / 1000.0; // 28.80 GIPS
        let ipc_ratio = (sim_ipc_16pe_parallel / 16.0).clamp(0.45, 0.85);
        let sust_gips = peak_gips * ipc_ratio;
        let power_w = 4.2; // ~0.26 W/PE + banked SRAM dynamic power in 5nm
        out.push(HardwareTargetEstimate {
            label: "ASIC TSMC 5nm (16-PE Cluster, 9MB SRAM)".into(),
            epistemic_tag: "[模型]",
            n_pe,
            slab_cap_slots: 262_144,
            cam_entries: 32_768,
            lut_or_kgates: format!("{:.1} kGE (~4.5 mm^2 die)", kgates),
            ff_count: ffs,
            bram_or_sram_kb: sram_kb,
            est_fmax_mhz: fmax,
            peak_gips,
            sustained_gips: sust_gips,
            est_power_w: power_w,
            gips_per_watt: sust_gips / power_w,
            notes: "1.8 GHz 2-stage pipeline, 16-bank 256b SRAM, ~4.5 mm^2 total die area".into(),
        });
    }

    // 4. ASIC Datacenter Accelerator: TSMC 5nm (16 Clusters = 256 PEs, 128 MB SRAM + HBM3)
    {
        let clusters = 16usize;
        let n_pe = clusters * 16; // 256 PEs
        let kgates = (clusters as f64) * 506.0 + 1200.0; // ~9.3 MGE (~75 mm^2 with 128MB SRAM)
        let ffs = clusters * (16 * 1420 + 6200);
        let sram_kb = (clusters as f64) * 8192.0 + 16384.0; // 144 MB total on-die SRAM
        let fmax = 1600.0; // 1.6 GHz
        let peak_gips = (n_pe as f64) * fmax / 1000.0; // 409.6 GIPS
        let sust_gips = peak_gips * 0.65; // ~266 GIPS sustained
        let power_w = 55.0; // 55W accelerator TDP
        out.push(HardwareTargetEstimate {
            label: "ASIC TSMC 5nm (256-PE Accelerator)".into(),
            epistemic_tag: "[模型]",
            n_pe,
            slab_cap_slots: 4_194_304,
            cam_entries: 524_288,
            lut_or_kgates: format!("{:.1} MGE (~75 mm^2 die)", kgates / 1000.0),
            ff_count: ffs,
            bram_or_sram_kb: sram_kb,
            est_fmax_mhz: fmax,
            peak_gips,
            sustained_gips: sust_gips,
            est_power_w: power_w,
            gips_per_watt: sust_gips / power_w,
            notes: "16x 16-PE clusters + 144MB SRAM + HBM3 spill; >4.8 GIPS/W".into(),
        });
    }

    // 5. Measured Reference Baselines: RTX 4080 Vulkan (`[实测]`) & 1T CPU (`[实测]`)
    out.push(HardwareTargetEstimate {
        label: "RTX 4080 Laptop GPU (Vulkan 1.3 SPIR-V)".into(),
        epistemic_tag: "[实测]",
        n_pe: 58, // 58 SMs
        slab_cap_slots: 263_168,
        cam_entries: 131_072,
        lut_or_kgates: "58 SMs (Ada SM 8.9)".into(),
        ff_count: 0,
        bram_or_sram_kb: 12_288.0 * 1024.0,
        est_fmax_mhz: 2280.0,
        peak_gips: 6.754, // BW ceiling from Track 28L
        sustained_gips: vulkan_rtx4080_omega_gips,
        est_power_w: 150.0, // Laptop TGP
        gips_per_watt: vulkan_rtx4080_omega_gips / 150.0,
        notes: "Live Vulkan 1.3 Omega(16,384x1,000) measured on local RTX 4080 Laptop".into(),
    });

    out.push(HardwareTargetEstimate {
        label: "Host x86-64 CPU 1T (in4in_gpu_slab_rs v0.2)".into(),
        epistemic_tag: "[实测]",
        n_pe: 1,
        slab_cap_slots: 65_536,
        cam_entries: 65_536,
        lut_or_kgates: "1 Core x86-64".into(),
        ff_count: 0,
        bram_or_sram_kb: 32_768.0,
        est_fmax_mhz: 5000.0,
        peak_gips: 0.002,
        sustained_gips: 0.00142, // Track 28K/28L 1T Omega 1.42M commits/s
        est_power_w: 25.0,       // Single boosted core package delta
        gips_per_watt: 0.00142 / 25.0,
        notes: "Track 28K/28L measured 1T CPU Omega(100k) = 1.42M commits/s".into(),
    });

    out
}
