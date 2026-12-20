# Adian Prefix-Parser SRS Non-Termination & Block-Transducer Duality (Pure Lean 4.36.0)

**Pure Lean 4.36.0** (`leanprover/lean4:v4.36.0`, **zero Mathlib**, **zero external dependencies**) formalization of:

1. A **constructive, choice-free 3-parameter infinite-family non-termination theorem** (`adian_general_family_not_terminating`) for Adian one-relation prefix-parser String Rewriting Systems (SRS), built directly via an inductive glider invariant (`Chain (p - 1)`) rather than finite trace unrolling.
2. **Verbatim Lean 4 non-termination proofs** (both explicit raw-trace certificates and `rfl` definitional-equality instantiations of the general family theorem) for two `TPDB-ARI` `CirponsMitchellSmith_25` (`SRS_Standard`) benchmarks that remained unresolved (`MAYBE`) across all solver configurations in TermCOMP `Y2025` and `Y2026`.
3. A **dual block-transducer certification library** (`AdianTransducer.lean`, `CertAdianBlock.lean`) providing exact trigger-elimination equivalence (`terminating_iff_rts`), kernel-decidable macro-block symbolic pumping (`BlockPumpingCert`), and monotone preorder absorbing-wall termination transducers (`WallTransducer`) with parameterized infinite-family instantiations.

> **Authorship & AI Transparency Notice:** This project was initiated, directed, and curated by **FWB1997** (human steward), while virtually all mathematical exploration, proof synthesis, Lean 4 formalization, and adversarial auditing were authored by **Gemini Neon (via Antigravity)**. Independent verification of mathematical soundness is provided directly by the **pure Lean 4.36.0 kernel** with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and **zero Mathlib**.

---

## Quick Verification (One Command)

Prerequisite: [elan / Lean 4](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). No Mathlib download or third-party Lake packages are required.

```bash
lake build
python3 scripts/verify_axioms.py
```

Both commands exit `0` with **0 errors**, **0 warnings**, **0 banned syntax hits** across all 11 Lean source files, and **exclusively standard Lean 4 foundational axioms** (`propext`, `Classical.choice`, `Quot.sound`, or none).

---

## 1. Constructive `adianSRS` & Two Open TermCOMP `CirponsMitchellSmith_25` Targets

In `AdianSRS/AdianPrefix.lean`, `adianSRS (u v : List Bool) : SRS (2 + u.length + v.length)` constructively defines the deterministic left-to-right Adian prefix-parser SRS for an arbitrary pair of binary words $(u, v)$ following Cirpons–Mitchell–Smith (WST 2025; `TermCOMP/TPDB-ARI` PR #11).

In `Benchmarks/T4_R3_Adian_Family_Inst.lean`, two `SRS_Standard` systems from `CirponsMitchellSmith_25` — both of which returned **`MAYBE` across all 7 solver configurations in TermCOMP `Y2025` and all 8 solver configurations in TermCOMP `Y2026`** (`AProVE26`, `matchbox-tc26`, `MnM-3.25`, `NaTT`, `Mint`, `MU-TERM`) — are proved **definitionally equal (`rfl`)** rule-for-rule to `adianSRS` and shown non-terminating in two independent ways (explicit raw self-embedding trace and direct instantiation of the general family theorem):

| TPDB-ARI Benchmark | $(p, q)$ | Alphabet / Rules | Upstream `.ari` SHA-256 | Definitional Equality (`rfl`) | Explicit Witness |
| :--- | :---: | :---: | :--- | :--- | :--- |
| `CirponsMitchellSmith_25/no_subst_ababbbbbba_baba` | $(2, 5)$ | 16 / 26 | `0b178d2354ba9301bbab9b0a8b9bcd7663a31045fb9c4bae726427a5f188c8f1` | `cms25_ababbbbbba_baba_rules_eq` | 129 raw steps / 15 macro-steps |
| `CirponsMitchellSmith_25/no_subst_abababbbba_bababa` | $(3, 3)$ | 18 / 30 | `86bf91888635533b523fb789732cb1d59fd70d5990efaa12164a5f4f22b441de` | `cms25_abababbbba_bababa_rules_eq` | 195 raw steps / 24 macro-steps |

Upstream `.ari` sources (verified rule-for-rule against `Benchmarks/T4_SRS_WNR_CMS25_*.lean`):
- https://github.com/TermCOMP/TPDB-ARI/blob/master/SRS_Standard/CirponsMitchellSmith_25/no_subst_ababbbbbba_baba.ari
- https://github.com/TermCOMP/TPDB-ARI/blob/master/SRS_Standard/CirponsMitchellSmith_25/no_subst_abababbbba_bababa.ari

> **Provenance Note (Unresolved in TermCOMP `Y2025`-`Y2026`; no prior public witnesses found):** Across all 16 recorded TermCOMP VBS editions (`Y2014`-`Y2026-1`), `TermCOMP/TPDB-ARI` PR #11, Cirpons–Mitchell–Smith's WST 2025 paper, `reiniscirpons/AdianSRS`, and `hivert/MonoidPresentation` (CPP 2026), we found no prior public non-termination witnesses for these two systems. Because Cirpons et al.'s WST 2025 Table 1 reports 75 unnamed offline non-terminating runs outside TermCOMP, unpublished offline witnesses cannot be ruled out.

---

## 2. General 3-Parameter Infinite-Family Theorem & Duality (`AdianSRS/CertAdianBlock.lean`)

`AdianSRS.adian_regeneration_blocking_duality` packages four parameterized infinite-family theorems:

1. **General Adian Word-Combinatorial Regeneration Family (`adian_general_family_not_terminating`, choice-free: `[propext, Quot.sound]` only)**:
   For every binary tail `t : List Bool` (forming an `a`-initial word $s = a \cdot t$) and all integers $p \ge 2$ and $q \ge 2$:

   $$\neg \mathrm{Terminating}(\mathrm{adianSRS}((s b)^p b^q s,\ (b s)^p))$$

   The proof constructs an inductive glider invariant `Chain (p - 1) T` and proves a parametric macro-cycle (`plus_macro_cycle`) preserving `Chain` without trace unrolling. Alphabet bit-flip (`adian_general_family_flip_not_terminating`) and word-swap (`adian_general_family_swap_not_terminating`, under $u[0] \neq v[0]$) symmetries follow via a generic SRS homomorphism reduction (`not_terminating_of_srs_equiv`).
2. **Adian Right-Cycling Wall-Blocking Family (`adianWallFamily_terminating`)**:
   For all $n \in \mathbb{N}$, `Terminating (adianWallFamily n)` for $u = b a^{n+2}$ and $v = a a$, proved via exact trigger-elimination equivalence (`terminating_iff_rts`) and spelling-length relative reduction (`terminating_of_rel_growing_trigger`).
3. **2-State Absorbing-Wall Transducer Family (`wallTransducerFamily_terminating`)**:
   For all $n \in \mathbb{N}$, `Terminating` of the non-1D-linear parser family with rules $W b \to W a^{n+2}$, $c a \to c b$, and $c b \to W$, proved via monotone preorder absorbing-wall transducers (`WallTransducer`).
4. **Parametric Macro-Block Run-Folding Pumping Family (`blockPumpingFamily_not_terminating`, `[propext]` only)**:
   Certifies $O(n)$-step loops in $O(1)$ proof size via `BlockPumpingCert` (`steps_run_fold_left`, `steps_run_fold_right`).

### Macro-Block Composition Breakdown

In `Benchmarks/T4_R3_CMS25_BlockPump_*.lean`, `BlockPumpingCert` combines parametric left/right run-folding edges (`MacroRule.runLeft` / `MacroRule.runRight`) with 10-step `MacroRule.trace` chunking:
- `no_subst_ababbbbbba_baba`: 129 raw steps packed into 15 macro-steps (8/129 steps via 2 parametric run-folds + 121/129 steps via 10-step trace chunks).
- `no_subst_abababbbba_bababa`: 195 raw steps packed into 24 macro-steps (44/195 steps via 8 parametric run-folds + 151/195 steps via 10-step trace chunks).

---

## Repository Layout

```text
.
├── lean-toolchain                                      # leanprover/lean4:v4.36.0
├── lakefile.lean                                       # Zero-dependency Lake build configuration
├── AdianBlockDuality.lean                              # Root library entrypoint
├── AdianSRS/
│   ├── Core.lean                                       # Pure SRS semantics (Rule, Step, Steps, Plus, Terminating)
│   ├── CertRight.lean                                  # Pure SRS trace checker, self-embedding & glider soundness
│   ├── AdianPrefix.lean                                # Constructive adianSRS & general 3-parameter infinite family
│   ├── AdianTransducer.lean                            # RTS equivalence, BlockPumpingCert, WallTransducer & 3 families
│   └── CertAdianBlock.lean                             # Unified duality theorem entrypoint
├── Benchmarks/
│   ├── T4_SRS_WNR_CMS25_ababbbbbba_baba.lean           # Verbatim TPDB-ARI CMS25 #1 (129-step raw self-embed)
│   ├── T4_SRS_WNR_CMS25_abababbbba_bababa.lean         # Verbatim TPDB-ARI CMS25 #2 (195-step raw self-embed)
│   ├── T4_R3_Adian_Family_Inst.lean                    # rfl TPDB equalities & sample parameterized instantiations
│   ├── T4_R3_CMS25_BlockPump_ababbbbbba_baba.lean      # Macro-block symbolic pumping proof #1 (129 -> 15)
│   └── T4_R3_CMS25_BlockPump_abababbbba_bababa.lean    # Macro-block symbolic pumping proof #2 (195 -> 24)
├── scripts/
│   └── verify_axioms.py                                # Zero-dependency anti-cheat & #print axioms verifier
├── .github/workflows/ci.yml                            # Automated Lean 4.36.0 build & axiom audit CI
├── LICENSE                                             # MIT License
└── README.md
```

---

## Scope & Honest Limitations

- This repository is a **Lean 4 formal proof library and certificate-verification kernel**, not a standalone automated termination solver.
- It proves non-termination for an infinite 3-parameter family of Adian prefix-parser SRSs (including two `CirponsMitchellSmith_25` TermCOMP benchmarks unresolved in `Y2025`-`Y2026`) and termination for two left-dual wall-blocking infinite families; it does **not** settle the remaining 27 open `CirponsMitchellSmith_25` systems in TPDB-ARI (many of which appear to be terminating systems embedding exponential counters).

## References

- R. Cirpons, J. D. Mitchell, F. L. Smith, *"Off with the head: termination provers and the word problem for 1-relation monoids"*, WST 2025 (`TermCOMP/TPDB-ARI` PR #11).
- S. I. Adian, *"Defining relations and algorithmic problems for groups and semigroups"*, Proc. Steklov Inst. Math. 85 (1966).

## License

Released under the [MIT License](LICENSE).
