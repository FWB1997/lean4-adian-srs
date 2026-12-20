/-
  AdianSRS/CertRight.lean
  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms)
  SRS Non-Termination Verification Kernel:
  1. Concrete Rewrite Trace Checker, Cycle & Self-Embedding Loop Refutation
  2. Parametric Glider Soundness
-/

import AdianSRS.Core

namespace AdianSRS

/-! ## Helper Combinators for Kernel-Decidable Universal Checks -/

def allFinAux (m : Nat) (P : Fin m -> Bool) : (i : Nat) -> i ≤ m -> Bool
  | 0, _ => true
  | i + 1, h =>
      let hi : i < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) h
      P ⟨i, hi⟩ && allFinAux m P i (Nat.le_of_lt hi)

def allFin (m : Nat) (P : Fin m -> Bool) : Bool :=
  allFinAux m P m (Nat.le_refl m)

theorem allFinAux_sound {m : Nat} {P : Fin m -> Bool} {i : Nat} {hi : i ≤ m}
    (h : allFinAux m P i hi = true) : ∀ (j : Fin m), j.val < i -> P j = true := by
  induction i with
  | zero =>
      intro j hj
      exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
      simp only [allFinAux, Bool.and_eq_true] at h
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · exact ih h.2 j hlt
      · have hfin : j = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hi⟩ := Fin.ext heq
        rw [hfin]
        exact h.1

theorem allFin_sound {m : Nat} {P : Fin m -> Bool}
    (h : allFin m P = true) (j : Fin m) : P j = true :=
  allFinAux_sound h j j.isLt

def allBool (P : Bool -> Bool) : Bool :=
  P false && P true

theorem allBool_sound {P : Bool -> Bool} (h : allBool P = true) (b : Bool) : P b = true := by
  simp only [allBool, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

/-! ## 1. SRS Concrete Rewrite Trace Checker & Self-Embedding Loop Refutation -/

structure TraceStep where
  pos : Nat
  ruleIdx : Nat
  deriving DecidableEq, Repr

/-- Apply a single concrete rewrite step `(pos, ruleIdx)` to word `w`. -/
def applyTraceStep {k : Nat} (R : SRS k) (w : List (Fin k)) (st : TraceStep) : Option (List (Fin k)) :=
  match R[st.ruleIdx]? with
  | none => none
  | some r =>
      let u := w.take st.pos
      let rest := w.drop st.pos
      if decide (st.pos ≤ w.length) && (rest.take r.lhs.length == r.lhs) then
        some (u ++ r.rhs ++ rest.drop r.lhs.length)
      else
        none

/-- Apply a sequence of concrete rewrite steps to word `w`. -/
def applyTrace {k : Nat} (R : SRS k) (w : List (Fin k)) : List TraceStep -> Option (List (Fin k))
  | [] => some w
  | st :: rest =>
      match applyTraceStep R w st with
      | none => none
      | some w' => applyTrace R w' rest

theorem applyTraceStep_sound {k : Nat} {R : SRS k} {w w' : List (Fin k)} {st : TraceStep}
    (h : applyTraceStep R w st = some w') : Step R w w' := by
  unfold applyTraceStep at h
  cases hget : R[st.ruleIdx]? with
  | none => simp [hget] at h
  | some r =>
      simp only [hget] at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hr : r ∈ R := List.mem_of_getElem? hget
        have hdecomp : w = w.take st.pos ++ r.lhs ++ (w.drop st.pos).drop r.lhs.length := by
          have h2 := (List.take_append_drop r.lhs.length (w.drop st.pos)).symm
          rw [hcond.2] at h2
          calc
            w = w.take st.pos ++ w.drop st.pos := (List.take_append_drop st.pos w).symm
            _ = w.take st.pos ++ (r.lhs ++ (w.drop st.pos).drop r.lhs.length) := congrArg (w.take st.pos ++ ·) h2
            _ = w.take st.pos ++ r.lhs ++ (w.drop st.pos).drop r.lhs.length := (List.append_assoc _ _ _).symm
        rw [hdecomp, ← h]
        exact Step.mk (w.take st.pos) ((w.drop st.pos).drop r.lhs.length) r hr
      · cases h

theorem applyTrace_steps_sound {k : Nat} {R : SRS k} {w w' : List (Fin k)} {ts : List TraceStep}
    (h : applyTrace R w ts = some w') : Steps R w w' := by
  induction ts generalizing w with
  | nil =>
      simp only [applyTrace, Option.some.injEq] at h
      subst h
      exact Steps.refl w
  | cons st rest ih =>
      simp only [applyTrace] at h
      cases hst : applyTraceStep R w st with
      | none => simp [hst] at h
      | some w1 =>
          simp only [hst] at h
          exact Steps.trans (Steps.single (applyTraceStep_sound hst)) (ih h)

theorem applyTrace_sound {k : Nat} {R : SRS k} {w w' : List (Fin k)} {ts : List TraceStep}
    (hts : ts ≠ []) (h : applyTrace R w ts = some w') : Plus R w w' := by
  cases ts with
  | nil => exact absurd rfl hts
  | cons st rest =>
      simp only [applyTrace] at h
      cases hst : applyTraceStep R w st with
      | none => simp [hst] at h
      | some w1 =>
          simp only [hst] at h
          exact Plus.trans_steps (Plus.single (applyTraceStep_sound hst)) (applyTrace_steps_sound h)

/-- Helper sequence for self-embedding loops: `f 0 = w`, `f (n+1) = u ++ f n ++ v`. -/
def embedSeq {k : Nat} (w u v : List (Fin k)) : Nat -> List (Fin k)
  | 0 => w
  | n + 1 => u ++ embedSeq w u v n ++ v

/-- Self-embedding loop refutation: `w ->+ u ++ w ++ v` implies `¬ Terminating R`. -/
theorem not_terminating_of_self_embed {k : Nat} {R : SRS k}
    (w u v : List (Fin k)) (ts : List TraceStep)
    (hts : ts ≠ []) (h : applyTrace R w ts = some (u ++ w ++ v)) :
    ¬ Terminating R := by
  have hbase : Plus R w (u ++ w ++ v) := applyTrace_sound hts h
  have hseq : ∀ n, Plus R (embedSeq w u v n) (embedSeq w u v (n + 1)) := by
    intro n
    induction n with
    | zero => exact hbase
    | succ m ih => exact Plus.context u v ih
  exact not_terminating_of_inf_plus (embedSeq w u v) hseq

/-- Kernel-decidable Bool checker for self-embedding loops `w ->+ u ++ w ++ v`. -/
def checkSelfEmbed {k : Nat} (R : SRS k) (w u v : List (Fin k)) (ts : List TraceStep) : Bool :=
  !ts.isEmpty && (applyTrace R w ts == some (u ++ w ++ v))

theorem not_terminating_of_checkSelfEmbed {k : Nat} {R : SRS k}
    (w u v : List (Fin k)) (ts : List TraceStep)
    (h : checkSelfEmbed R w u v ts = true) :
    ¬ Terminating R := by
  unfold checkSelfEmbed at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have hts : ts ≠ [] := by
    intro hnil
    subst hnil
    simp at h
  exact not_terminating_of_self_embed w u v ts hts h.2

/-- Restricted-language cycle refutation: `w ∈ L` and `w ->+ w` implies `¬ TerminatingOn R L`. -/
theorem not_terminatingOn_of_cycle {k : Nat} {R : SRS k} {L : List (Fin k) -> Prop}
    (w : List (Fin k)) (ts : List TraceStep)
    (hL : L w) (hts : ts ≠ []) (h : applyTrace R w ts = some w) :
    ¬ TerminatingOn R L := by
  have hloop : Plus R w w := applyTrace_sound hts h
  exact not_terminatingOn_of_inf_plus (fun _ => w) hL (fun _ => hloop)

/-- Kernel-decidable Bool checker for exact cycles `w ->+ w`. -/
def checkCycle {k : Nat} (R : SRS k) (w : List (Fin k)) (ts : List TraceStep) : Bool :=
  !ts.isEmpty && (applyTrace R w ts == some w)

theorem not_terminatingOn_of_checkCycle {k : Nat} {R : SRS k} {L : List (Fin k) -> Prop}
    (w : List (Fin k)) (ts : List TraceStep)
    (hL : L w) (h : checkCycle R w ts = true) :
    ¬ TerminatingOn R L := by
  unfold checkCycle at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have hts : ts ≠ [] := by
    intro hnil
    subst hnil
    simp at h
  exact not_terminatingOn_of_cycle w ts hL hts h.2

theorem not_terminating_of_checkCycle {k : Nat} {R : SRS k}
    (w : List (Fin k)) (ts : List TraceStep)
    (h : checkCycle R w ts = true) :
    ¬ Terminating R := by
  unfold checkCycle at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have hts : ts ≠ [] := by
    intro hnil
    subst hnil
    simp at h
  have hloop : Plus R w w := applyTrace_sound hts h.2
  exact not_terminating_of_inf_plus (fun _ => w) (fun _ => hloop)

/-! ## 2. SRS Parametric Glider Soundness -/

theorem not_terminating_of_glider {k : Nat} {R : SRS k}
    (W : Nat -> List (Fin k)) (h : ∀ n, Plus R (W n) (W (n + 1))) :
    ¬ Terminating R :=
  not_terminating_of_inf_plus W h

theorem not_terminatingOn_of_glider {k : Nat} {R : SRS k} {L : List (Fin k) -> Prop}
    (W : Nat -> List (Fin k)) (hL : L (W 0)) (h : ∀ n, Plus R (W n) (W (n + 1))) :
    ¬ TerminatingOn R L :=
  not_terminatingOn_of_inf_plus W hL h

end AdianSRS
