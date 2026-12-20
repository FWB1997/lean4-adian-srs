/-
  AdianSRS/Core.lean
  Pure Lean 4.36.0 (zero Mathlib) core definitions for String Rewriting Systems (SRS):
  exact context rewriting (`Step`, `Steps`, `Plus`), global termination (`Terminating`),
  language-restricted termination (`TerminatingOn`), and infinite-chain refutation.
-/

namespace AdianSRS

/-! ## 1. String Rewriting Systems (SRS) -/

structure Rule (k : Nat) where
  lhs : List (Fin k)
  rhs : List (Fin k)
  deriving DecidableEq, Repr

abbrev SRS (k : Nat) := List (Rule k)

/-- One-step rewrite relation `Step R x y` meaning `x ->_R y`. -/
inductive Step {k : Nat} (R : SRS k) : List (Fin k) -> List (Fin k) -> Prop where
  | mk (u v : List (Fin k)) (r : Rule k) (hr : r ∈ R) :
      Step R (u ++ r.lhs ++ v) (u ++ r.rhs ++ v)

/-- Reflexive transitive closure `x ->*_R y`. -/
inductive Steps {k : Nat} (R : SRS k) : List (Fin k) -> List (Fin k) -> Prop where
  | refl (x : List (Fin k)) : Steps R x x
  | tail {x y z : List (Fin k)} : Steps R x y -> Step R y z -> Steps R x z

/-- Non-empty transitive closure `x ->+_R y`. -/
inductive Plus {k : Nat} (R : SRS k) : List (Fin k) -> List (Fin k) -> Prop where
  | single {x y : List (Fin k)} : Step R x y -> Plus R x y
  | tail {x y z : List (Fin k)} : Plus R x y -> Step R y z -> Plus R x z

theorem Steps.single {k : Nat} {R : SRS k} {x y : List (Fin k)} (h : Step R x y) : Steps R x y :=
  Steps.tail (Steps.refl x) h

theorem Steps.trans {k : Nat} {R : SRS k} {x y z : List (Fin k)}
    (h1 : Steps R x y) (h2 : Steps R y z) : Steps R x z := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact Steps.tail ih hstep

theorem Plus.toSteps {k : Nat} {R : SRS k} {x y : List (Fin k)} (h : Plus R x y) : Steps R x y := by
  induction h with
  | single hs => exact Steps.single hs
  | tail _ hs ih => exact Steps.tail ih hs

theorem Plus.trans {k : Nat} {R : SRS k} {x y z : List (Fin k)}
    (h1 : Plus R x y) (h2 : Plus R y z) : Plus R x z := by
  induction h2 with
  | single hs => exact Plus.tail h1 hs
  | tail _ hs ih => exact Plus.tail ih hs

theorem Plus.trans_steps {k : Nat} {R : SRS k} {x y z : List (Fin k)}
    (h1 : Plus R x y) (h2 : Steps R y z) : Plus R x z := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact Plus.tail ih hs

theorem Steps.snoc_plus {k : Nat} {R : SRS k} {x y z : List (Fin k)}
    (h1 : Steps R x y) (h2 : Step R y z) : Plus R x z := by
  induction h1 generalizing z with
  | refl => exact Plus.single h2
  | tail _ hs ih => exact Plus.tail (ih hs) h2

theorem Steps.trans_plus {k : Nat} {R : SRS k} {x y z : List (Fin k)}
    (h1 : Steps R x y) (h2 : Plus R y z) : Plus R x z := by
  induction h2 with
  | single hs => exact Steps.snoc_plus h1 hs
  | tail _ hs ih => exact Plus.tail ih hs

theorem Plus.exists_first_step {k : Nat} {R : SRS k} {x y : List (Fin k)}
    (h : Plus R x y) : ∃ m, Step R x m ∧ Steps R m y := by
  induction h with
  | single hs => exact ⟨_, hs, Steps.refl _⟩
  | tail _ hs ih =>
      rcases ih with ⟨m, hxm, hmy⟩
      exact ⟨m, hxm, Steps.tail hmy hs⟩

theorem Step.context {k : Nat} {R : SRS k} {x y : List (Fin k)}
    (p q : List (Fin k)) (h : Step R x y) : Step R (p ++ x ++ q) (p ++ y ++ q) := by
  cases h with
  | mk u v r hr =>
      have h1 : p ++ (u ++ r.lhs ++ v) ++ q = (p ++ u) ++ r.lhs ++ (v ++ q) := by
        simp [List.append_assoc]
      have h2 : p ++ (u ++ r.rhs ++ v) ++ q = (p ++ u) ++ r.rhs ++ (v ++ q) := by
        simp [List.append_assoc]
      rw [h1, h2]
      exact Step.mk (p ++ u) (v ++ q) r hr

theorem Steps.context {k : Nat} {R : SRS k} {x y : List (Fin k)}
    (p q : List (Fin k)) (h : Steps R x y) : Steps R (p ++ x ++ q) (p ++ y ++ q) := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hs ih => exact Steps.tail ih (Step.context p q hs)

theorem Plus.context {k : Nat} {R : SRS k} {x y : List (Fin k)}
    (p q : List (Fin k)) (h : Plus R x y) : Plus R (p ++ x ++ q) (p ++ y ++ q) := by
  induction h with
  | single hs => exact Plus.single (Step.context p q hs)
  | tail _ hs ih => exact Plus.tail ih (Step.context p q hs)

/-- Reversed step relation `RevStep R y x` means `x ->_R y` (descending direction for WellFounded). -/
abbrev RevStep {k : Nat} (R : SRS k) (y x : List (Fin k)) : Prop := Step R x y

/-- Global strong normalization (termination on ALL finite words). -/
def Terminating {k : Nat} (R : SRS k) : Prop :=
  WellFounded (RevStep R)

/-- Language-restricted termination (ONLY on words satisfying predicate `L`). -/
def TerminatingOn {k : Nat} (R : SRS k) (L : List (Fin k) -> Prop) : Prop :=
  ∀ w, L w -> Acc (RevStep R) w

/-- Accessibility propagates forward along `Step`, `Steps`, and `Plus`. -/
theorem acc_step {k : Nat} {R : SRS k} {x y : List (Fin k)}
    (hx : Acc (RevStep R) x) (h : Step R x y) : Acc (RevStep R) y :=
  hx.inv h

theorem acc_steps {k : Nat} {R : SRS k} {x y : List (Fin k)}
    (hx : Acc (RevStep R) x) (h : Steps R x y) : Acc (RevStep R) y := by
  induction h with
  | refl => exact hx
  | tail _ hs ih => exact ih.inv hs

theorem acc_plus {k : Nat} {R : SRS k} {x y : List (Fin k)}
    (hx : Acc (RevStep R) x) (h : Plus R x y) : Acc (RevStep R) y :=
  acc_steps hx h.toSteps

/-- General well-foundedness refutation: any infinite step sequence refutes `Acc`. -/
theorem not_acc_of_inf_step {α : Type} {rel : α -> α -> Prop} {x : α}
    (hx : Acc rel x) :
    ∀ f : Nat -> α, f 0 = x -> (∀ n, rel (f (n + 1)) (f n)) -> False := by
  induction hx with
  | intro x _ ih =>
      intro f hf0 hseq
      have h1 : rel (f 1) x := by
        rw [← hf0]
        exact hseq 0
      exact ih (f 1) h1 (fun n => f (n + 1)) rfl (fun n => hseq (n + 1))

/-- Non-termination from an infinite `Step` sequence. -/
theorem not_terminating_of_inf_step {k : Nat} {R : SRS k}
    (f : Nat -> List (Fin k)) (hseq : ∀ n, Step R (f n) (f (n + 1))) :
    ¬ Terminating R := by
  intro hwf
  exact not_acc_of_inf_step (hwf.apply (f 0)) f rfl hseq

theorem acc_plus_steps {k : Nat} {R : SRS k} {x y : List (Fin k)}
    (hx : Acc (fun b a => Plus R a b) x) (h : Steps R x y) : Acc (fun b a => Plus R a b) y := by
  induction h with
  | refl => exact hx
  | tail _ hs ih => exact ih.inv (Plus.single hs)

/-- Non-termination from an infinite `Plus` sequence (e.g. cycles or parametric gliders). -/
theorem acc_of_rev_plus {k : Nat} {R : SRS k} {x : List (Fin k)}
    (hx : Acc (RevStep R) x) : Acc (fun b a => Plus R a b) x := by
  induction hx with
  | intro x _ ih =>
      apply Acc.intro
      intro y hxy
      rcases hxy.exists_first_step with ⟨m, hxm, hmy⟩
      exact acc_plus_steps (ih m hxm) hmy

theorem not_terminating_of_inf_plus {k : Nat} {R : SRS k}
    (f : Nat -> List (Fin k)) (hseq : ∀ n, Plus R (f n) (f (n + 1))) :
    ¬ Terminating R := by
  intro hwf
  exact not_acc_of_inf_step (acc_of_rev_plus (hwf.apply (f 0))) f rfl hseq

/-- Non-termination on a restricted language `L` when the start word is in `L`. -/
theorem not_terminatingOn_of_inf_plus {k : Nat} {R : SRS k} {L : List (Fin k) -> Prop}
    (f : Nat -> List (Fin k)) (h0 : L (f 0)) (hseq : ∀ n, Plus R (f n) (f (n + 1))) :
    ¬ TerminatingOn R L := by
  intro ht
  exact not_acc_of_inf_step (acc_of_rev_plus (ht (f 0) h0)) f rfl hseq

end AdianSRS
