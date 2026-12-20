/-
  Benchmarks/T4_R3_CMS25_BlockPump_abababbbba_bababa.lean
  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms)
  Target: TPDB-ARI SRS_Standard/CirponsMitchellSmith_25/no_subst_abababbbba_bababa.ari
  SHA-256: 86bf91888635533b523fb789732cb1d59fd70d5990efaa12164a5f4f22b441de
  Method: Macro-Block Transducer Parametric Run-Folding `BlockPumpingCert`
          (195 raw steps compressed to 24 macro-steps,
           compression ratio 8.12x, 8 parametric run-fold edges)
  Verified strictly via `AdianSRS.AdianTransducer.not_terminating_of_block_pumping`.
-/

import AdianSRS.Core
import AdianSRS.AdianTransducer

open AdianSRS

namespace Benchmarks.T4_R3_CMS25_BlockPump_abababbbba_bababa

def s0 : Fin 18 := ⟨0, by decide⟩ -- a
def s1 : Fin 18 := ⟨1, by decide⟩ -- b
def s2 : Fin 18 := ⟨2, by decide⟩ -- A
def s3 : Fin 18 := ⟨3, by decide⟩ -- AB
def s4 : Fin 18 := ⟨4, by decide⟩ -- ABA
def s5 : Fin 18 := ⟨5, by decide⟩ -- ABAB
def s6 : Fin 18 := ⟨6, by decide⟩ -- ABABA
def s7 : Fin 18 := ⟨7, by decide⟩ -- ABABAB
def s8 : Fin 18 := ⟨8, by decide⟩ -- ABABABB
def s9 : Fin 18 := ⟨9, by decide⟩ -- ABABABBB
def s10 : Fin 18 := ⟨10, by decide⟩ -- ABABABBBB
def s11 : Fin 18 := ⟨11, by decide⟩ -- ABABABBBBA
def s12 : Fin 18 := ⟨12, by decide⟩ -- B
def s13 : Fin 18 := ⟨13, by decide⟩ -- BA
def s14 : Fin 18 := ⟨14, by decide⟩ -- BAB
def s15 : Fin 18 := ⟨15, by decide⟩ -- BABA
def s16 : Fin 18 := ⟨16, by decide⟩ -- BABAB
def s17 : Fin 18 := ⟨17, by decide⟩ -- BABABA

def R : SRS 18 := [
  { lhs := [s2, s0], rhs := [s2, s2] }, -- r0: A a -> A A
  { lhs := [s2, s1], rhs := [s3] }, -- r1: A b -> AB
  { lhs := [s3, s0], rhs := [s4] }, -- r2: AB a -> ABA
  { lhs := [s3, s1], rhs := [s3, s12] }, -- r3: AB b -> AB B
  { lhs := [s4, s0], rhs := [s4, s2] }, -- r4: ABA a -> ABA A
  { lhs := [s4, s1], rhs := [s5] }, -- r5: ABA b -> ABAB
  { lhs := [s5, s0], rhs := [s6] }, -- r6: ABAB a -> ABABA
  { lhs := [s5, s1], rhs := [s5, s12] }, -- r7: ABAB b -> ABAB B
  { lhs := [s6, s0], rhs := [s6, s2] }, -- r8: ABABA a -> ABABA A
  { lhs := [s6, s1], rhs := [s7] }, -- r9: ABABA b -> ABABAB
  { lhs := [s7, s0], rhs := [s7, s2] }, -- r10: ABABAB a -> ABABAB A
  { lhs := [s7, s1], rhs := [s8] }, -- r11: ABABAB b -> ABABABB
  { lhs := [s8, s0], rhs := [s8, s2] }, -- r12: ABABABB a -> ABABABB A
  { lhs := [s8, s1], rhs := [s9] }, -- r13: ABABABB b -> ABABABBB
  { lhs := [s9, s0], rhs := [s9, s2] }, -- r14: ABABABBB a -> ABABABBB A
  { lhs := [s9, s1], rhs := [s10] }, -- r15: ABABABBB b -> ABABABBBB
  { lhs := [s10, s0], rhs := [s11] }, -- r16: ABABABBBB a -> ABABABBBBA
  { lhs := [s10, s1], rhs := [s10, s12] }, -- r17: ABABABBBB b -> ABABABBBB B
  { lhs := [s11], rhs := [s1, s0, s1, s0, s1, s0] }, -- r18: ABABABBBBA -> b a b a b a
  { lhs := [s12, s0], rhs := [s13] }, -- r19: B a -> BA
  { lhs := [s12, s1], rhs := [s12, s12] }, -- r20: B b -> B B
  { lhs := [s13, s0], rhs := [s13, s2] }, -- r21: BA a -> BA A
  { lhs := [s13, s1], rhs := [s14] }, -- r22: BA b -> BAB
  { lhs := [s14, s0], rhs := [s15] }, -- r23: BAB a -> BABA
  { lhs := [s14, s1], rhs := [s14, s12] }, -- r24: BAB b -> BAB B
  { lhs := [s15, s0], rhs := [s15, s2] }, -- r25: BABA a -> BABA A
  { lhs := [s15, s1], rhs := [s16] }, -- r26: BABA b -> BABAB
  { lhs := [s16, s0], rhs := [s17] }, -- r27: BABAB a -> BABABA
  { lhs := [s16, s1], rhs := [s16, s12] }, -- r28: BABAB b -> BABAB B
  { lhs := [s17], rhs := [s0, s1, s0, s1, s0, s1, s1, s1, s1, s0] } -- r29: BABABA -> a b a b a b b b b a
]

def cert : BlockPumpingCert 18 where
  startWord := [s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s0, s1, s0, s1, s0]
  leftGrow := [s7]
  rightGrow := [s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
  macros := [
    MacroRule.runLeft [s2] [s0] [s2] [⟨0, 0⟩],
    MacroRule.runLeft [s12] [s1] [s12] [⟨0, 20⟩],
    MacroRule.runRight [s9] [s11] [s1, s0, s1, s0] [⟨1, 18⟩, ⟨0, 15⟩, ⟨0, 16⟩],
    MacroRule.runRight [s12] [s17] [s1, s1, s1, s1, s0] [⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 27⟩],
    MacroRule.runRight [s14] [s17] [s1, s0, s1, s1, s1, s1, s0] [⟨1, 29⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 27⟩],
    MacroRule.runRight [s16] [s17] [s1, s0, s1, s0, s1, s1, s1, s1, s0] [⟨1, 29⟩, ⟨0, 27⟩],
    MacroRule.runLeft [s13] [s1, s0, s1, s1, s1, s1, s0] [s16, s12, s12] [⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 28⟩, ⟨1, 20⟩, ⟨2, 20⟩, ⟨3, 19⟩],
    MacroRule.trace [s12, s16, s12, s0, s1, s0, s1, s0] [s14, s0, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0] [⟨2, 19⟩, ⟨2, 22⟩, ⟨2, 23⟩, ⟨2, 26⟩, ⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩],
    MacroRule.trace [s12, s14, s0, s1, s0] [s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0] [⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 27⟩, ⟨0, 29⟩],
    MacroRule.trace [s14, s12, s0, s1, s0, s1, s0] [s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0] [⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 27⟩, ⟨0, 29⟩],
    MacroRule.trace [s12, s12, s0, s1, s0, s1, s0] [s16, s0, s1, s1, s1, s1, s0] [⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩],
    MacroRule.trace [s12, s16, s16, s0] [s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0] [⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 27⟩, ⟨0, 29⟩],
    MacroRule.trace [s12, s14, s16, s0] [s16, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0] [⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩],
    MacroRule.trace [s3, s12, s16, s0] [s5, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0] [⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 2⟩, ⟨0, 5⟩],
    MacroRule.trace [s5, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1] [s7, s3, s12, s12, s14, s12] [⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 10⟩, ⟨1, 1⟩, ⟨1, 3⟩, ⟨2, 20⟩, ⟨3, 20⟩, ⟨4, 19⟩, ⟨4, 22⟩, ⟨4, 24⟩],
    MacroRule.trace [s12, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1] [s14, s12, s12, s16, s12] [⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 24⟩, ⟨1, 20⟩, ⟨2, 20⟩, ⟨3, 19⟩, ⟨3, 22⟩, ⟨3, 23⟩, ⟨3, 26⟩, ⟨3, 28⟩],
    MacroRule.trace [s12, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1] [s14, s12, s12, s14, s12, s12, s12] [⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 24⟩, ⟨1, 20⟩, ⟨2, 20⟩, ⟨3, 19⟩, ⟨3, 22⟩, ⟨3, 24⟩, ⟨4, 20⟩, ⟨5, 20⟩],
    MacroRule.trace [s12, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1] [s16, s12, s12, s14, s12] [⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 28⟩, ⟨1, 20⟩, ⟨2, 20⟩, ⟨3, 19⟩, ⟨3, 22⟩, ⟨3, 24⟩],
    MacroRule.trace [s12, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0] [s14, s12, s12, s17] [⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 24⟩, ⟨1, 20⟩, ⟨2, 20⟩, ⟨3, 19⟩, ⟨3, 22⟩, ⟨3, 23⟩, ⟨3, 26⟩, ⟨3, 27⟩],
    MacroRule.trace [s17] [s0, s1, s0, s1, s0, s1, s1, s1, s1, s0] [⟨0, 29⟩]
  ]
  chain := [
    ⟨17, 7, 1⟩,
    ⟨16, 8, 1⟩,
    ⟨14, 8, 1⟩,
    ⟨12, 9, 1⟩,
    ⟨10, 10, 1⟩,
    ⟨8, 11, 1⟩,
    ⟨6, 9, 1⟩,
    ⟨4, 10, 1⟩,
    ⟨2, 12, 1⟩,
    ⟨0, 13, 1⟩,
    ⟨0, 14, 1⟩,
    ⟨5, 1, 2⟩,
    ⟨7, 15, 1⟩,
    ⟨11, 1, 2⟩,
    ⟨13, 16, 1⟩,
    ⟨19, 17, 1⟩,
    ⟨23, 1, 2⟩,
    ⟨25, 18, 1⟩,
    ⟨26, 3, 2⟩,
    ⟨25, 4, 1⟩,
    ⟨23, 3, 2⟩,
    ⟨22, 4, 1⟩,
    ⟨21, 3, 1⟩,
    ⟨21, 19, 1⟩
  ]

theorem not_terminating : ¬ Terminating R :=
  not_terminating_of_block_pumping R cert (by decide)

end Benchmarks.T4_R3_CMS25_BlockPump_abababbbba_bababa

#print axioms Benchmarks.T4_R3_CMS25_BlockPump_abababbbba_bababa.not_terminating
