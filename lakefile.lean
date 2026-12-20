import Lake
open Lake DSL

package «lean4-adian-srs» where
  version := v!"0.1.0"

lean_lib AdianSRS where
  roots := #[
    `AdianSRS.Core,
    `AdianSRS.CertRight,
    `AdianSRS.AdianPrefix,
    `AdianSRS.AdianTransducer,
    `AdianSRS.CertAdianBlock
  ]

lean_lib Benchmarks where
  roots := #[
    `Benchmarks.T4_SRS_WNR_CMS25_ababbbbbba_baba,
    `Benchmarks.T4_SRS_WNR_CMS25_abababbbba_bababa,
    `Benchmarks.T4_R3_Adian_Family_Inst,
    `Benchmarks.T4_R3_CMS25_BlockPump_ababbbbbba_baba,
    `Benchmarks.T4_R3_CMS25_BlockPump_abababbbba_bababa
  ]

@[default_target]
lean_lib AdianBlockDuality where
