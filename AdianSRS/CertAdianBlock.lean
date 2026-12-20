/-
  AdianSRS/CertAdianBlock.lean
  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero admit, zero native_decide, zero custom axioms)

  Tool A Unified Entrypoint — Adian Prefix-Parser Block-Transducer & Regeneration-Blocking Duality Theory.
  Unifies:
  1. `AdianSRS.AdianPrefix`:
     - Constructive general definition `adianSRS (u v : List Bool)` matching TPDB-ARI `CirponsMitchellSmith_25` verbatim;
     - Generic homomorphism / isomorphism preservation (`not_terminating_of_srs_equiv`) and constructive invariant refutation;
     - Word-combinatorial infinite-family non-termination theorem (`adian_general_family_not_terminating`
       and `adian_abpq_not_terminating` for all `2 ≤ p, 2 ≤ q`, plus bit-flip and word-swap symmetries).
  2. `AdianSRS.AdianTransducer`:
     - Exact trigger-elimination equivalence (`terminating_iff_rts`);
     - Right Dual: compressed macro-block symbolic pumping (`BlockPumpingCert`, `not_terminating_of_block_pumping`,
       `blockPumpingFamily_not_terminating`);
     - Left Dual: monotone preorder absorbing-wall transducer (`WallTransducer`, `WallBlockingCert`,
       `terminating_of_wall_transducer_removal`, `terminating_of_wall_blocking`, `terminating_of_adian_wall_blocking`,
       `adianWallFamily_terminating`, `wallTransducerFamily_terminating`).
-/

import AdianSRS.AdianPrefix
import AdianSRS.AdianTransducer

namespace AdianSRS

/-- Unified Tool A Duality Theorem (`adian_regeneration_blocking_duality`):
    Packages the Regeneration-vs-Blocking duality across four parameterized infinite families of
    Adian one-relation prefix-parser systems and macro-block transducers:
    - Regeneration (Right Dual): ∀ `t : List Bool`, `2 ≤ p`, `2 ≤ q`,
      `¬ Terminating (adianSRS (adianWordU (false :: t) p q) (adianWordV (false :: t) p))`
    - Wall-Blocking (Left Dual): ∀ `n : Nat`, `Terminating (adianWallFamily n)`
      and `Terminating (wallTransducerFamily n)`
    - Macro-Block Pumping (Right Dual): ∀ `n : Nat`, `¬ Terminating (blockPumpingFamily n)`. -/
theorem adian_regeneration_blocking_duality :
    (∀ (t : List Bool) (p q : Nat), 2 ≤ p → 2 ≤ q →
      ¬ Terminating (adianSRS (adianWordU (false :: t) p q) (adianWordV (false :: t) p))) ∧
    (∀ n : Nat, Terminating (adianWallFamily n)) ∧
    (∀ n : Nat, Terminating (wallTransducerFamily n)) ∧
    (∀ n : Nat, ¬ Terminating (blockPumpingFamily n)) :=
  ⟨adian_general_family_not_terminating,
   adianWallFamily_terminating,
   wallTransducerFamily_terminating,
   blockPumpingFamily_not_terminating⟩

end AdianSRS

#print axioms AdianSRS.adian_regeneration_blocking_duality
