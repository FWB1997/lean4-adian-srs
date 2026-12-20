/-
  Benchmarks/T4_R3_CMS25_BlockPump_ababbbbbba_baba.lean
  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms)
  Target: TPDB-ARI SRS_Standard/CirponsMitchellSmith_25/no_subst_ababbbbbba_baba.ari
  SHA-256: 0b178d2354ba9301bbab9b0a8b9bcd7663a31045fb9c4bae726427a5f188c8f1
  Method: Macro-Block Transducer Parametric Run-Folding `BlockPumpingCert`
          (129 raw steps compressed to 15 macro-steps,
           compression ratio 8.6x, 2 parametric run-fold edges)
  Verified strictly via `AdianSRS.AdianTransducer.not_terminating_of_block_pumping`.
-/

import AdianSRS.Core
import AdianSRS.AdianTransducer

open AdianSRS

namespace Benchmarks.T4_R3_CMS25_BlockPump_ababbbbbba_baba

def s0 : Fin 16 := ⟨0, by decide⟩ -- a
def s1 : Fin 16 := ⟨1, by decide⟩ -- b
def s2 : Fin 16 := ⟨2, by decide⟩ -- A
def s3 : Fin 16 := ⟨3, by decide⟩ -- AB
def s4 : Fin 16 := ⟨4, by decide⟩ -- ABA
def s5 : Fin 16 := ⟨5, by decide⟩ -- ABAB
def s6 : Fin 16 := ⟨6, by decide⟩ -- ABABB
def s7 : Fin 16 := ⟨7, by decide⟩ -- ABABBB
def s8 : Fin 16 := ⟨8, by decide⟩ -- ABABBBB
def s9 : Fin 16 := ⟨9, by decide⟩ -- ABABBBBB
def s10 : Fin 16 := ⟨10, by decide⟩ -- ABABBBBBB
def s11 : Fin 16 := ⟨11, by decide⟩ -- ABABBBBBBA
def s12 : Fin 16 := ⟨12, by decide⟩ -- B
def s13 : Fin 16 := ⟨13, by decide⟩ -- BA
def s14 : Fin 16 := ⟨14, by decide⟩ -- BAB
def s15 : Fin 16 := ⟨15, by decide⟩ -- BABA

def R : SRS 16 := [
  { lhs := [s2, s0], rhs := [s2, s2] }, -- r0: A a -> A A
  { lhs := [s2, s1], rhs := [s3] }, -- r1: A b -> AB
  { lhs := [s3, s0], rhs := [s4] }, -- r2: AB a -> ABA
  { lhs := [s3, s1], rhs := [s3, s12] }, -- r3: AB b -> AB B
  { lhs := [s4, s0], rhs := [s4, s2] }, -- r4: ABA a -> ABA A
  { lhs := [s4, s1], rhs := [s5] }, -- r5: ABA b -> ABAB
  { lhs := [s5, s0], rhs := [s5, s2] }, -- r6: ABAB a -> ABAB A
  { lhs := [s5, s1], rhs := [s6] }, -- r7: ABAB b -> ABABB
  { lhs := [s6, s0], rhs := [s6, s2] }, -- r8: ABABB a -> ABABB A
  { lhs := [s6, s1], rhs := [s7] }, -- r9: ABABB b -> ABABBB
  { lhs := [s7, s0], rhs := [s7, s2] }, -- r10: ABABBB a -> ABABBB A
  { lhs := [s7, s1], rhs := [s8] }, -- r11: ABABBB b -> ABABBBB
  { lhs := [s8, s0], rhs := [s8, s2] }, -- r12: ABABBBB a -> ABABBBB A
  { lhs := [s8, s1], rhs := [s9] }, -- r13: ABABBBB b -> ABABBBBB
  { lhs := [s9, s0], rhs := [s9, s2] }, -- r14: ABABBBBB a -> ABABBBBB A
  { lhs := [s9, s1], rhs := [s10] }, -- r15: ABABBBBB b -> ABABBBBBB
  { lhs := [s10, s0], rhs := [s11] }, -- r16: ABABBBBBB a -> ABABBBBBBA
  { lhs := [s10, s1], rhs := [s10, s12] }, -- r17: ABABBBBBB b -> ABABBBBBB B
  { lhs := [s11], rhs := [s1, s0, s1, s0] }, -- r18: ABABBBBBBA -> b a b a
  { lhs := [s12, s0], rhs := [s13] }, -- r19: B a -> BA
  { lhs := [s12, s1], rhs := [s12, s12] }, -- r20: B b -> B B
  { lhs := [s13, s0], rhs := [s13, s2] }, -- r21: BA a -> BA A
  { lhs := [s13, s1], rhs := [s14] }, -- r22: BA b -> BAB
  { lhs := [s14, s0], rhs := [s15] }, -- r23: BAB a -> BABA
  { lhs := [s14, s1], rhs := [s14, s12] }, -- r24: BAB b -> BAB B
  { lhs := [s15], rhs := [s0, s1, s0, s1, s1, s1, s1, s1, s1, s0] } -- r25: BABA -> a b a b b b b b b a
]

def cert : BlockPumpingCert 16 where
  startWord := [s3, s12, s12, s12, s12, s14, s12, s12, s12, s12, s14, s12, s12, s12, s12, s14, s12, s12, s12, s12, s14, s12, s12, s12, s12, s0, s1, s0]
  leftGrow := [s5]
  rightGrow := [s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0]
  macros := [
    MacroRule.runLeft [s2] [s0] [s2] [⟨0, 0⟩],
    MacroRule.runLeft [s12] [s1] [s12] [⟨0, 20⟩],
    MacroRule.runRight [s9] [s11] [s1, s0] [⟨1, 18⟩, ⟨0, 15⟩, ⟨0, 16⟩],
    MacroRule.runRight [s12] [s15] [s1, s1, s1, s1, s1, s1, s0] [⟨1, 25⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩],
    MacroRule.runRight [s14] [s15] [s1, s0, s1, s1, s1, s1, s1, s1, s0] [⟨1, 25⟩, ⟨0, 23⟩],
    MacroRule.runLeft [s13] [s1, s1, s1, s1, s1, s1, s0] [s14, s12, s12, s12, s12] [⟨0, 22⟩, ⟨0, 24⟩, ⟨1, 20⟩, ⟨2, 20⟩, ⟨3, 20⟩, ⟨4, 20⟩, ⟨5, 19⟩],
    MacroRule.trace [s12, s12, s12, s0, s1, s0] [s14, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0] [⟨2, 19⟩, ⟨2, 22⟩, ⟨2, 23⟩, ⟨2, 25⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 25⟩, ⟨0, 19⟩, ⟨0, 22⟩],
    MacroRule.trace [s12, s14, s12, s14, s0] [s14, s0, s1, s1, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0] [⟨3, 23⟩, ⟨3, 25⟩, ⟨2, 19⟩, ⟨2, 22⟩, ⟨2, 23⟩, ⟨2, 25⟩, ⟨1, 23⟩, ⟨1, 25⟩, ⟨0, 19⟩, ⟨0, 22⟩],
    MacroRule.trace [s12, s12, s14, s0] [s0, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0] [⟨2, 23⟩, ⟨2, 25⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 25⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 25⟩],
    MacroRule.trace [s12, s14, s12, s0, s1, s0] [s0, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s1, s1, s0] [⟨2, 19⟩, ⟨2, 22⟩, ⟨2, 23⟩, ⟨2, 25⟩, ⟨1, 23⟩, ⟨1, 25⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 25⟩],
    MacroRule.trace [s12, s12, s14, s14, s0] [s14, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s1, s1, s0] [⟨3, 23⟩, ⟨3, 25⟩, ⟨2, 23⟩, ⟨2, 25⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 25⟩, ⟨0, 19⟩, ⟨0, 22⟩],
    MacroRule.trace [s3, s12, s12, s0, s1, s0] [s5, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1, s1, s1, s1, s1, s0] [⟨2, 19⟩, ⟨2, 22⟩, ⟨2, 23⟩, ⟨2, 25⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 25⟩, ⟨0, 2⟩, ⟨0, 5⟩],
    MacroRule.trace [s5, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1] [s5, s3, s12, s12, s12, s12, s14, s12] [⟨0, 6⟩, ⟨1, 1⟩, ⟨1, 3⟩, ⟨2, 20⟩, ⟨3, 20⟩, ⟨4, 20⟩, ⟨5, 20⟩, ⟨6, 19⟩, ⟨6, 22⟩, ⟨6, 24⟩],
    MacroRule.trace [s12, s0, s1, s1, s1, s1, s1, s1, s0, s1, s1] [s14, s12, s12, s12, s12, s14, s12] [⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 24⟩, ⟨1, 20⟩, ⟨2, 20⟩, ⟨3, 20⟩, ⟨4, 20⟩, ⟨5, 19⟩, ⟨5, 22⟩, ⟨5, 24⟩],
    MacroRule.trace [s12, s0, s1, s1, s1, s1, s1, s1, s0, s1, s0] [s14, s12, s12, s12, s12, s15] [⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 24⟩, ⟨1, 20⟩, ⟨2, 20⟩, ⟨3, 20⟩, ⟨4, 20⟩, ⟨5, 19⟩, ⟨5, 22⟩, ⟨5, 23⟩],
    MacroRule.trace [s15] [s0, s1, s0, s1, s1, s1, s1, s1, s1, s0] [⟨0, 25⟩]
  ]
  chain := [
    ⟨22, 6, 1⟩,
    ⟨19, 7, 1⟩,
    ⟨17, 8, 1⟩,
    ⟨14, 9, 1⟩,
    ⟨11, 6, 1⟩,
    ⟨8, 10, 1⟩,
    ⟨6, 8, 1⟩,
    ⟨3, 8, 1⟩,
    ⟨0, 11, 1⟩,
    ⟨0, 12, 1⟩,
    ⟨7, 1, 4⟩,
    ⟨11, 13, 1⟩,
    ⟨17, 1, 4⟩,
    ⟨21, 14, 1⟩,
    ⟨26, 15, 1⟩
  ]

theorem not_terminating : ¬ Terminating R :=
  not_terminating_of_block_pumping R cert (by decide)

end Benchmarks.T4_R3_CMS25_BlockPump_ababbbbbba_baba

#print axioms Benchmarks.T4_R3_CMS25_BlockPump_ababbbbbba_baba.not_terminating
