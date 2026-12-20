/-
  Benchmarks/T4_R3_Adian_Family_Inst.lean
  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms)

  Zero-search, zero-trace-unrolling deductive instantiations of `AdianSRS.AdianPrefix`:
  1. Exact TPDB-ARI `CirponsMitchellSmith_25/no_subst_ababbbbbba_baba` (`p = 2, q = 5`, 16 symbols, 26 rules)
     with verbatim definitional rule-table equality (`rfl`) against
     `Benchmarks.T4_SRS_WNR_CMS25_ababbbbbba_baba.R`.
  2. Exact TPDB-ARI `CirponsMitchellSmith_25/no_subst_abababbbba_bababa` (`p = 3, q = 3`, 18 symbols, 30 rules)
     with verbatim definitional rule-table equality (`rfl`) against
     `Benchmarks.T4_SRS_WNR_CMS25_abababbbba_bababa.R`.
  3. Sample larger-parameter instantiations (direct application of the parameterized theorem):
     - `(p = 2, q = 1000)` (1,011 symbols, 2,016 rules)
     - `(p = 50, q = 1000)` (1,203 symbols, 2,400 rules)
     - `(p = 1000, q = 1000000)` (1,004,003 symbols, 2,008,000 rules)
  4. Generalized arbitrary `a`-initial word `s` instances (and bit-flipped / swapped symmetries):
     - `s = "aba"`, `p = 10, q = 200` (`u = (abab)^10 b^200 aba`, `v = (baba)^10`)
     - `s = "aa"`, `p = 2, q = 2` (`u = (aab)^2 b^2 aa`, `v = (baa)^2`)
     - Bit-flipped `b`-initial instance `(p = 2, q = 5)` and word-swapped instance `(p = 3, q = 3)`.
-/

import AdianSRS.Core
import AdianSRS.AdianPrefix
import Benchmarks.T4_SRS_WNR_CMS25_ababbbbbba_baba
import Benchmarks.T4_SRS_WNR_CMS25_abababbbba_bababa

open AdianSRS

namespace Benchmarks.T4_R3_Adian_Family_Inst

/-! ## 1. Exact TPDB-ARI `no_subst_ababbbbbba_baba` (`p = 2, q = 5`) -/

theorem cms25_ababbbbbba_baba_rules_eq :
    adianSRS (abpqWordU 2 5) (abpqWordV 2) =
    Benchmarks.T4_SRS_WNR_CMS25_ababbbbbba_baba.R :=
  rfl

theorem cms25_ababbbbbba_baba_rule_count :
    (adianSRS (abpqWordU 2 5) (abpqWordV 2)).length = 26 :=
  rfl

theorem cms25_ababbbbbba_baba_not_terminating_via_family :
    ¬ Terminating Benchmarks.T4_SRS_WNR_CMS25_ababbbbbba_baba.R :=
  not_terminating_of_srs_eq cms25_ababbbbbba_baba_rules_eq
    (adian_abpq_not_terminating 2 5 (by decide) (by decide))

/-! ## 2. Exact TPDB-ARI `no_subst_abababbbba_bababa` (`p = 3, q = 3`) -/

theorem cms25_abababbbba_bababa_rules_eq :
    adianSRS (abpqWordU 3 3) (abpqWordV 3) =
    Benchmarks.T4_SRS_WNR_CMS25_abababbbba_bababa.R :=
  rfl

theorem cms25_abababbbba_bababa_rule_count :
    (adianSRS (abpqWordU 3 3) (abpqWordV 3)).length = 30 :=
  rfl

theorem cms25_abababbbba_bababa_not_terminating_via_family :
    ¬ Terminating Benchmarks.T4_SRS_WNR_CMS25_abababbbba_bababa.R :=
  not_terminating_of_srs_eq cms25_abababbbba_bababa_rules_eq
    (adian_abpq_not_terminating 3 3 (by decide) (by decide))

/-! ## 3. Sample Larger-Parameter Instantiations (Direct Theorem Application) -/

/-- `(p = 2, q = 1000)`: `|u| = 1005`, `|v| = 4`, alphabet = 1,011, rules = 2,016. -/
theorem adian_abpq_2_1000_not_terminating :
    ¬ Terminating (adianSRS (abpqWordU 2 1000) (abpqWordV 2)) :=
  adian_abpq_not_terminating 2 1000 (by decide) (by decide)

theorem adian_abpq_2_1000_rule_count :
    (adianSRS (abpqWordU 2 1000) (abpqWordV 2)).length = 2016 := by
  rw [adianSRS_abpq_length 2 1000 (by decide)]

/-- `(p = 50, q = 1000)`: `|u| = 1101`, `|v| = 100`, alphabet = 1,203, rules = 2,400. -/
theorem adian_abpq_50_1000_not_terminating :
    ¬ Terminating (adianSRS (abpqWordU 50 1000) (abpqWordV 50)) :=
  adian_abpq_not_terminating 50 1000 (by decide) (by decide)

theorem adian_abpq_50_1000_rule_count :
    (adianSRS (abpqWordU 50 1000) (abpqWordV 50)).length = 2400 := by
  rw [adianSRS_abpq_length 50 1000 (by decide)]

/-- `(p = 1000, q = 1000000)`: `|u| = 1,002,001`, `|v| = 2,000`, alphabet = 1,004,003, rules = 2,008,000. -/
theorem adian_abpq_1000_1000000_not_terminating :
    ¬ Terminating (adianSRS (abpqWordU 1000 1000000) (abpqWordV 1000)) :=
  adian_abpq_not_terminating 1000 1000000 (by decide) (by decide)

theorem adian_abpq_1000_1000000_rule_count :
    (adianSRS (abpqWordU 1000 1000000) (abpqWordV 1000)).length = 2008000 := by
  rw [adianSRS_abpq_length 1000 1000000 (by decide)]

/-! ## 4. Generalized Arbitrary-Word `s` & Symmetry Instantiations -/

/-- Non-alternating block word `s = "aa"` (`[false, false]`), `p = 2, q = 2`:
    `u = aabaabbbaa`, `v = baabaa` (18 symbols, 30 rules). -/
theorem adian_general_aa_2_2_not_terminating :
    ¬ Terminating (adianSRS (adianWordU [false, false] 2 2) (adianWordV [false, false] 2)) :=
  adian_general_family_not_terminating [false] 2 2 (by decide) (by decide)

/-- General multi-symbol block word `s = "aba"` (`[false, true, false]`), `p = 10, q = 200`:
    `u = (abab)^10 b^200 aba`, `v = (baba)^10` (285 symbols, 564 rules). -/
theorem adian_general_aba_10_200_not_terminating :
    ¬ Terminating (adianSRS (adianWordU [false, true, false] 10 200) (adianWordV [false, true, false] 10)) :=
  adian_general_family_not_terminating [true, false] 10 200 (by decide) (by decide)

/-- Bit-flipped (`b`-initial) instance of `(p = 2, q = 5)`:
    `u = babaaaaaab`, `v = abab` (16 symbols, 26 rules). -/
theorem adian_flipped_2_5_not_terminating :
    ¬ Terminating (adianSRS ((abpqWordU 2 5).map (! ·)) ((abpqWordV 2).map (! ·))) :=
  adian_general_family_flip_not_terminating [] 2 5 (by decide) (by decide)

/-- Word-swapped `(v, u)` instance of `(p = 3, q = 3)`:
    `u' = bababa`, `v' = abababbbba` (18 symbols, 30 rules). -/
theorem adian_swapped_3_3_not_terminating :
    ¬ Terminating (adianSRS (abpqWordV 3) (abpqWordU 3 3)) :=
  adian_general_family_swap_not_terminating [] 3 3 (by decide) (by decide)

end Benchmarks.T4_R3_Adian_Family_Inst

#print axioms Benchmarks.T4_R3_Adian_Family_Inst.cms25_ababbbbbba_baba_rules_eq
#print axioms Benchmarks.T4_R3_Adian_Family_Inst.cms25_ababbbbbba_baba_not_terminating_via_family
#print axioms Benchmarks.T4_R3_Adian_Family_Inst.cms25_abababbbba_bababa_rules_eq
#print axioms Benchmarks.T4_R3_Adian_Family_Inst.cms25_abababbbba_bababa_not_terminating_via_family
#print axioms Benchmarks.T4_R3_Adian_Family_Inst.adian_abpq_2_1000_not_terminating
#print axioms Benchmarks.T4_R3_Adian_Family_Inst.adian_abpq_50_1000_not_terminating
#print axioms Benchmarks.T4_R3_Adian_Family_Inst.adian_abpq_1000_1000000_not_terminating
#print axioms Benchmarks.T4_R3_Adian_Family_Inst.adian_general_aa_2_2_not_terminating
#print axioms Benchmarks.T4_R3_Adian_Family_Inst.adian_general_aba_10_200_not_terminating
#print axioms Benchmarks.T4_R3_Adian_Family_Inst.adian_flipped_2_5_not_terminating
#print axioms Benchmarks.T4_R3_Adian_Family_Inst.adian_swapped_3_3_not_terminating
