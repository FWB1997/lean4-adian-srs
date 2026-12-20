/-
  Benchmarks/T4_SRS_WNR_CMS25_abababbbba_bababa.lean
  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms)
  Target: TPDB-ARI SRS_Standard/CirponsMitchellSmith_25/no_subst_abababbbba_bababa.ari
  Source: https://github.com/TermCOMP/TPDB-ARI/blob/master/SRS_Standard/CirponsMitchellSmith_25/no_subst_abababbbba_bababa.ari
  SHA-256: 86bf91888635533b523fb789732cb1d59fd70d5990efaa12164a5f4f22b441de
  TermCOMP VBS History (all 16 editions Y2014-Y2026-1): {'Y2025': 'MAYBE', 'Y2026': 'MAYBE'} (strictly ALL-HISTORY-MAYBE)
  Method: Self-embedding loop w ->^195 u ++ w ++ v (Right v3 Adian multi-block hunter)
  Alphabet (18): s0='a', s1='b', s2='A', s3='AB', s4='ABA', s5='ABAB', s6='ABABA', s7='ABABAB', s8='ABABABB', s9='ABABABBB', s10='ABABABBBB', s11='ABABABBBBA', s12='B', s13='BA', s14='BAB', s15='BABA', s16='BABAB', s17='BABABA'
-/

import AdianSRS.Core
import AdianSRS.CertRight

open AdianSRS

namespace Benchmarks.T4_SRS_WNR_CMS25_abababbbba_bababa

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

def w : List (Fin 18) := [s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s17]
def u : List (Fin 18) := [s7]
def v : List (Fin 18) := [s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]

def pre0 : List (Fin 18) := [s3, s12, s12, s14, s12, s12, s14]
def core0 : List (Fin 18) := [s12, s12, s16, s17]
def coreNxt0 : List (Fin 18) := [s15, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def suf0 : List (Fin 18) := []
def ts0 : List TraceStep := [⟨3, 29⟩, ⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩]
def w1 : List (Fin 18) := [s3, s12, s12, s14, s12, s12, s14, s15, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def pre1 : List (Fin 18) := [s3, s12, s12, s14, s12]
def core1 : List (Fin 18) := [s12, s14, s15, s1, s0]
def coreNxt1 : List (Fin 18) := [s17, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def suf1 : List (Fin 18) := [s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def ts1 : List TraceStep := [⟨2, 26⟩, ⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 27⟩]
def w2 : List (Fin 18) := [s3, s12, s12, s14, s12, s17, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def pre2 : List (Fin 18) := [s3, s12]
def core2 : List (Fin 18) := [s12, s14, s12, s17]
def coreNxt2 : List (Fin 18) := [s13, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def suf2 : List (Fin 18) := [s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def ts2 : List TraceStep := [⟨3, 29⟩, ⟨2, 19⟩, ⟨2, 22⟩, ⟨2, 23⟩, ⟨2, 26⟩, ⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩]
def w3 : List (Fin 18) := [s3, s12, s13, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def pre3 : List (Fin 18) := []
def core3 : List (Fin 18) := [s3, s12, s13, s1, s0, s1, s0]
def coreNxt3 : List (Fin 18) := [s4, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def suf3 : List (Fin 18) := [s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def ts3 : List TraceStep := [⟨2, 22⟩, ⟨2, 23⟩, ⟨2, 26⟩, ⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 2⟩]
def w4 : List (Fin 18) := [s4, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def pre4 : List (Fin 18) := []
def core4 : List (Fin 18) := [s4, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1]
def coreNxt4 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12]
def suf4 : List (Fin 18) := [s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def ts4 : List TraceStep := [⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 10⟩, ⟨1, 1⟩, ⟨1, 3⟩, ⟨2, 20⟩, ⟨3, 20⟩, ⟨4, 19⟩, ⟨4, 22⟩, ⟨4, 24⟩, ⟨5, 20⟩]
def w5 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def pre5 : List (Fin 18) := [s7, s3, s12, s12, s14, s12]
def core5 : List (Fin 18) := [s12, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1]
def coreNxt5 : List (Fin 18) := [s12, s14, s12, s12, s16, s12, s12]
def suf5 : List (Fin 18) := [s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def ts5 : List TraceStep := [⟨0, 20⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 24⟩, ⟨2, 20⟩, ⟨3, 20⟩, ⟨4, 19⟩, ⟨4, 22⟩, ⟨4, 23⟩, ⟨4, 26⟩, ⟨4, 28⟩, ⟨5, 20⟩]
def w6 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def pre6 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12]
def core6 : List (Fin 18) := [s12, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def coreNxt6 : List (Fin 18) := [s12, s14, s12, s12, s14, s12, s12, s13]
def suf6 : List (Fin 18) := [s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def ts6 : List TraceStep := [⟨0, 20⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 24⟩, ⟨2, 20⟩, ⟨3, 20⟩, ⟨4, 19⟩, ⟨4, 22⟩, ⟨4, 24⟩, ⟨5, 20⟩, ⟨6, 20⟩, ⟨7, 19⟩]
def w7 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12, s13, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def pre7 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12]
def core7 : List (Fin 18) := [s13, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def coreNxt7 : List (Fin 18) := [s16, s12, s12, s14, s12, s12, s13]
def suf7 : List (Fin 18) := [s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def ts7 : List TraceStep := [⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 28⟩, ⟨1, 20⟩, ⟨2, 20⟩, ⟨3, 19⟩, ⟨3, 22⟩, ⟨3, 24⟩, ⟨4, 20⟩, ⟨5, 20⟩, ⟨6, 19⟩]
def w8 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s13, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def pre8 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12]
def core8 : List (Fin 18) := [s13, s1, s1, s1, s1, s0, s1, s0, s1, s0]
def coreNxt8 : List (Fin 18) := [s14, s12, s14, s0, s1, s0, s1, s1, s1, s1, s0]
def suf8 : List (Fin 18) := [s1, s1, s1, s1, s0]
def ts8 : List TraceStep := [⟨0, 22⟩, ⟨0, 24⟩, ⟨1, 20⟩, ⟨2, 20⟩, ⟨3, 19⟩, ⟨3, 22⟩, ⟨3, 23⟩, ⟨3, 26⟩, ⟨3, 27⟩, ⟨3, 29⟩, ⟨2, 19⟩, ⟨2, 22⟩]
def w9 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s14, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def pre9 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12]
def core9 : List (Fin 18) := [s14, s12, s14, s0, s1, s0]
def coreNxt9 : List (Fin 18) := [s16, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def suf9 : List (Fin 18) := [s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def ts9 : List TraceStep := [⟨2, 23⟩, ⟨2, 26⟩, ⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 23⟩, ⟨0, 26⟩]
def w10 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s16, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def pre10 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14]
def core10 : List (Fin 18) := [s12, s12, s16, s0]
def coreNxt10 : List (Fin 18) := [s16, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def suf10 : List (Fin 18) := [s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def ts10 : List TraceStep := [⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩]
def w11 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s16, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def pre11 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12]
def core11 : List (Fin 18) := [s12, s14, s16, s0]
def coreNxt11 : List (Fin 18) := [s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def suf11 : List (Fin 18) := [s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def ts11 : List TraceStep := [⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 27⟩, ⟨0, 29⟩]
def w12 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def pre12 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12]
def core12 : List (Fin 18) := [s12, s16, s12, s0, s1, s0, s1, s0]
def coreNxt12 : List (Fin 18) := [s16, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0]
def suf12 : List (Fin 18) := [s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def ts12 : List TraceStep := [⟨2, 19⟩, ⟨2, 22⟩, ⟨2, 23⟩, ⟨2, 26⟩, ⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩]
def w13 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s14, s12, s16, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def pre13 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12]
def core13 : List (Fin 18) := [s14, s12, s16, s0]
def coreNxt13 : List (Fin 18) := [s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def suf13 : List (Fin 18) := [s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def ts13 : List TraceStep := [⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 27⟩, ⟨0, 29⟩]
def w14 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s12, s12, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def pre14 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14]
def core14 : List (Fin 18) := [s12, s12, s0, s1, s0, s1, s0]
def coreNxt14 : List (Fin 18) := [s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def suf14 : List (Fin 18) := [s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def ts14 : List TraceStep := [⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 27⟩, ⟨0, 29⟩]
def w15 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s12, s12, s14, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def pre15 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16]
def core15 : List (Fin 18) := [s12, s12, s14, s0, s1, s0]
def coreNxt15 : List (Fin 18) := [s14, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def suf15 : List (Fin 18) := [s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def ts15 : List TraceStep := [⟨2, 23⟩, ⟨2, 26⟩, ⟨2, 27⟩, ⟨2, 29⟩, ⟨1, 19⟩, ⟨1, 22⟩, ⟨1, 23⟩, ⟨1, 26⟩, ⟨1, 27⟩, ⟨1, 29⟩, ⟨0, 19⟩, ⟨0, 22⟩]
def w16 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16, s14, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def pre16 : List (Fin 18) := [s7, s3, s12, s12, s14, s12, s12, s14, s12, s12, s16]
def core16 : List (Fin 18) := [s14, s0, s1, s0]
def coreNxt16 : List (Fin 18) := [s17]
def suf16 : List (Fin 18) := [s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0, s1, s1, s1, s1, s0]
def ts16 : List TraceStep := [⟨0, 23⟩, ⟨0, 26⟩, ⟨0, 27⟩]

theorem chunk0 : Plus R w (w1) := by
  have hcore : Plus R core0 coreNxt0 :=
    applyTrace_sound (by decide) (rfl : applyTrace R core0 ts0 = some coreNxt0)
  have hctx : Plus R (pre0 ++ core0 ++ suf0) (pre0 ++ coreNxt0 ++ suf0) :=
    Plus.context pre0 suf0 hcore
  have h1 : w = pre0 ++ core0 ++ suf0 := rfl
  have h2 : pre0 ++ coreNxt0 ++ suf0 = (w1) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk1 : Steps R w1 (w2) := by
  have hcore : Steps R core1 coreNxt1 :=
    applyTrace_steps_sound (rfl : applyTrace R core1 ts1 = some coreNxt1)
  have hctx : Steps R (pre1 ++ core1 ++ suf1) (pre1 ++ coreNxt1 ++ suf1) :=
    Steps.context pre1 suf1 hcore
  have h1 : w1 = pre1 ++ core1 ++ suf1 := rfl
  have h2 : pre1 ++ coreNxt1 ++ suf1 = (w2) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk2 : Steps R w2 (w3) := by
  have hcore : Steps R core2 coreNxt2 :=
    applyTrace_steps_sound (rfl : applyTrace R core2 ts2 = some coreNxt2)
  have hctx : Steps R (pre2 ++ core2 ++ suf2) (pre2 ++ coreNxt2 ++ suf2) :=
    Steps.context pre2 suf2 hcore
  have h1 : w2 = pre2 ++ core2 ++ suf2 := rfl
  have h2 : pre2 ++ coreNxt2 ++ suf2 = (w3) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk3 : Steps R w3 (w4) := by
  have hcore : Steps R core3 coreNxt3 :=
    applyTrace_steps_sound (rfl : applyTrace R core3 ts3 = some coreNxt3)
  have hctx : Steps R (pre3 ++ core3 ++ suf3) (pre3 ++ coreNxt3 ++ suf3) :=
    Steps.context pre3 suf3 hcore
  have h1 : w3 = pre3 ++ core3 ++ suf3 := rfl
  have h2 : pre3 ++ coreNxt3 ++ suf3 = (w4) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk4 : Steps R w4 (w5) := by
  have hcore : Steps R core4 coreNxt4 :=
    applyTrace_steps_sound (rfl : applyTrace R core4 ts4 = some coreNxt4)
  have hctx : Steps R (pre4 ++ core4 ++ suf4) (pre4 ++ coreNxt4 ++ suf4) :=
    Steps.context pre4 suf4 hcore
  have h1 : w4 = pre4 ++ core4 ++ suf4 := rfl
  have h2 : pre4 ++ coreNxt4 ++ suf4 = (w5) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk5 : Steps R w5 (w6) := by
  have hcore : Steps R core5 coreNxt5 :=
    applyTrace_steps_sound (rfl : applyTrace R core5 ts5 = some coreNxt5)
  have hctx : Steps R (pre5 ++ core5 ++ suf5) (pre5 ++ coreNxt5 ++ suf5) :=
    Steps.context pre5 suf5 hcore
  have h1 : w5 = pre5 ++ core5 ++ suf5 := rfl
  have h2 : pre5 ++ coreNxt5 ++ suf5 = (w6) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk6 : Steps R w6 (w7) := by
  have hcore : Steps R core6 coreNxt6 :=
    applyTrace_steps_sound (rfl : applyTrace R core6 ts6 = some coreNxt6)
  have hctx : Steps R (pre6 ++ core6 ++ suf6) (pre6 ++ coreNxt6 ++ suf6) :=
    Steps.context pre6 suf6 hcore
  have h1 : w6 = pre6 ++ core6 ++ suf6 := rfl
  have h2 : pre6 ++ coreNxt6 ++ suf6 = (w7) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk7 : Steps R w7 (w8) := by
  have hcore : Steps R core7 coreNxt7 :=
    applyTrace_steps_sound (rfl : applyTrace R core7 ts7 = some coreNxt7)
  have hctx : Steps R (pre7 ++ core7 ++ suf7) (pre7 ++ coreNxt7 ++ suf7) :=
    Steps.context pre7 suf7 hcore
  have h1 : w7 = pre7 ++ core7 ++ suf7 := rfl
  have h2 : pre7 ++ coreNxt7 ++ suf7 = (w8) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk8 : Steps R w8 (w9) := by
  have hcore : Steps R core8 coreNxt8 :=
    applyTrace_steps_sound (rfl : applyTrace R core8 ts8 = some coreNxt8)
  have hctx : Steps R (pre8 ++ core8 ++ suf8) (pre8 ++ coreNxt8 ++ suf8) :=
    Steps.context pre8 suf8 hcore
  have h1 : w8 = pre8 ++ core8 ++ suf8 := rfl
  have h2 : pre8 ++ coreNxt8 ++ suf8 = (w9) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk9 : Steps R w9 (w10) := by
  have hcore : Steps R core9 coreNxt9 :=
    applyTrace_steps_sound (rfl : applyTrace R core9 ts9 = some coreNxt9)
  have hctx : Steps R (pre9 ++ core9 ++ suf9) (pre9 ++ coreNxt9 ++ suf9) :=
    Steps.context pre9 suf9 hcore
  have h1 : w9 = pre9 ++ core9 ++ suf9 := rfl
  have h2 : pre9 ++ coreNxt9 ++ suf9 = (w10) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk10 : Steps R w10 (w11) := by
  have hcore : Steps R core10 coreNxt10 :=
    applyTrace_steps_sound (rfl : applyTrace R core10 ts10 = some coreNxt10)
  have hctx : Steps R (pre10 ++ core10 ++ suf10) (pre10 ++ coreNxt10 ++ suf10) :=
    Steps.context pre10 suf10 hcore
  have h1 : w10 = pre10 ++ core10 ++ suf10 := rfl
  have h2 : pre10 ++ coreNxt10 ++ suf10 = (w11) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk11 : Steps R w11 (w12) := by
  have hcore : Steps R core11 coreNxt11 :=
    applyTrace_steps_sound (rfl : applyTrace R core11 ts11 = some coreNxt11)
  have hctx : Steps R (pre11 ++ core11 ++ suf11) (pre11 ++ coreNxt11 ++ suf11) :=
    Steps.context pre11 suf11 hcore
  have h1 : w11 = pre11 ++ core11 ++ suf11 := rfl
  have h2 : pre11 ++ coreNxt11 ++ suf11 = (w12) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk12 : Steps R w12 (w13) := by
  have hcore : Steps R core12 coreNxt12 :=
    applyTrace_steps_sound (rfl : applyTrace R core12 ts12 = some coreNxt12)
  have hctx : Steps R (pre12 ++ core12 ++ suf12) (pre12 ++ coreNxt12 ++ suf12) :=
    Steps.context pre12 suf12 hcore
  have h1 : w12 = pre12 ++ core12 ++ suf12 := rfl
  have h2 : pre12 ++ coreNxt12 ++ suf12 = (w13) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk13 : Steps R w13 (w14) := by
  have hcore : Steps R core13 coreNxt13 :=
    applyTrace_steps_sound (rfl : applyTrace R core13 ts13 = some coreNxt13)
  have hctx : Steps R (pre13 ++ core13 ++ suf13) (pre13 ++ coreNxt13 ++ suf13) :=
    Steps.context pre13 suf13 hcore
  have h1 : w13 = pre13 ++ core13 ++ suf13 := rfl
  have h2 : pre13 ++ coreNxt13 ++ suf13 = (w14) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk14 : Steps R w14 (w15) := by
  have hcore : Steps R core14 coreNxt14 :=
    applyTrace_steps_sound (rfl : applyTrace R core14 ts14 = some coreNxt14)
  have hctx : Steps R (pre14 ++ core14 ++ suf14) (pre14 ++ coreNxt14 ++ suf14) :=
    Steps.context pre14 suf14 hcore
  have h1 : w14 = pre14 ++ core14 ++ suf14 := rfl
  have h2 : pre14 ++ coreNxt14 ++ suf14 = (w15) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk15 : Steps R w15 (w16) := by
  have hcore : Steps R core15 coreNxt15 :=
    applyTrace_steps_sound (rfl : applyTrace R core15 ts15 = some coreNxt15)
  have hctx : Steps R (pre15 ++ core15 ++ suf15) (pre15 ++ coreNxt15 ++ suf15) :=
    Steps.context pre15 suf15 hcore
  have h1 : w15 = pre15 ++ core15 ++ suf15 := rfl
  have h2 : pre15 ++ coreNxt15 ++ suf15 = (w16) := rfl
  rw [h1, ← h2]; exact hctx
theorem chunk16 : Steps R w16 (u ++ w ++ v) := by
  have hcore : Steps R core16 coreNxt16 :=
    applyTrace_steps_sound (rfl : applyTrace R core16 ts16 = some coreNxt16)
  have hctx : Steps R (pre16 ++ core16 ++ suf16) (pre16 ++ coreNxt16 ++ suf16) :=
    Steps.context pre16 suf16 hcore
  have h1 : w16 = pre16 ++ core16 ++ suf16 := rfl
  have h2 : pre16 ++ coreNxt16 ++ suf16 = (u ++ w ++ v) := rfl
  rw [h1, ← h2]; exact hctx

theorem hloop : Plus R w (u ++ w ++ v) :=
  Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (chunk0) chunk1) chunk2) chunk3) chunk4) chunk5) chunk6) chunk7) chunk8) chunk9) chunk10) chunk11) chunk12) chunk13) chunk14) chunk15) chunk16

theorem not_terminating : ¬ Terminating R := by
  have hseq : ∀ n, Plus R (embedSeq w u v n) (embedSeq w u v (n + 1)) := by
    intro n
    induction n with
    | zero => exact hloop
    | succ m ih => exact Plus.context u v ih
  exact not_terminating_of_inf_plus (embedSeq w u v) hseq

end Benchmarks.T4_SRS_WNR_CMS25_abababbbba_bababa

#print axioms Benchmarks.T4_SRS_WNR_CMS25_abababbbba_bababa.not_terminating
