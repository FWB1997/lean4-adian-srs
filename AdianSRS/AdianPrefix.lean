/-
  AdianSRS/AdianPrefix.lean
  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms)

  Constructive theory of Adian Prefix-Parser String Rewriting Systems (Cirpons-Mitchell-Smith, WST 2025):
  1. Generic SRS homomorphism / isomorphism preservation (`not_terminating_of_srs_equiv`)
     and constructive invariant non-termination (`not_terminating_of_invariant`).
  2. Exact constructive definition `adianSRS (u v : List Bool) : SRS (2 + u.length + v.length)`
     matching the canonical TPDB-ARI `CirponsMitchellSmith_25` rule table verbatim.
  3. General single-step & multi-step prefix absorption lemmas for arbitrary binary words `(u, v)`.
  4. General Word-Combinatorial Infinite-Family Non-Termination Theorem:
       For EVERY binary word `s = false :: t` (starting with `a`), EVERY `p ≥ 2`, and EVERY `q ≥ 2`:
         `¬ Terminating (adianSRS ((s ++ [b])^p ++ b^q ++ s) ((b :: s)^p))`
     via a completely constructive `Chain` glider invariant (zero search, zero trace unrolling).
  5. Sharp specialization to the canonical TPDB-ARI family `(ab)^p b^q a = (ba)^p` (`p ≥ 2, q ≥ 2`),
     plus alphabet bit-flip (`a ↔ b`) and word-swap (`u ↔ v`) symmetry corollaries.
-/

import AdianSRS.Core

namespace AdianSRS

/-! ## 1. Generic SRS Homomorphism / Isomorphism & Invariant Refutation -/

theorem Step.map {k1 k2 : Nat} {R1 : SRS k1} {R2 : SRS k2}
    (f : Fin k1 → Fin k2)
    (hmap : ∀ r ∈ R1, ({ lhs := r.lhs.map f, rhs := r.rhs.map f } : Rule k2) ∈ R2)
    {x y : List (Fin k1)} (h : Step R1 x y) :
    Step R2 (x.map f) (y.map f) := by
  cases h with
  | mk u v r hr =>
      have h1 : (u ++ r.lhs ++ v).map f = u.map f ++ r.lhs.map f ++ v.map f := by
        simp [List.map_append]
      have h2 : (u ++ r.rhs ++ v).map f = u.map f ++ r.rhs.map f ++ v.map f := by
        simp [List.map_append]
      rw [h1, h2]
      exact Step.mk (u.map f) (v.map f) { lhs := r.lhs.map f, rhs := r.rhs.map f } (hmap r hr)

theorem acc_revStep_of_map {k1 k2 : Nat} {R1 : SRS k1} {R2 : SRS k2}
    (f : Fin k1 → Fin k2)
    (hmap : ∀ r ∈ R1, ({ lhs := r.lhs.map f, rhs := r.rhs.map f } : Rule k2) ∈ R2) :
    ∀ {y : List (Fin k2)}, Acc (RevStep R2) y → ∀ x : List (Fin k1), x.map f = y → Acc (RevStep R1) x := by
  intro y hacc
  induction hacc with
  | intro y _ ih =>
      intro x hx
      apply Acc.intro
      intro x' hstep
      have hstep2 : Step R2 y (x'.map f) := by
        rw [← hx]
        exact Step.map f hmap hstep
      exact ih (x'.map f) hstep2 x' rfl

/-- Reusable homomorphism / isomorphism / rule-inclusion preservation of non-termination:
    if `f : Fin k1 → Fin k2` maps every rule of `R1` into `R2`, then `¬ Terminating R1 → ¬ Terminating R2`. -/
theorem not_terminating_of_srs_equiv {k1 k2 : Nat} {R1 : SRS k1} {R2 : SRS k2}
    (f : Fin k1 → Fin k2)
    (hmap : ∀ r ∈ R1, ({ lhs := r.lhs.map f, rhs := r.rhs.map f } : Rule k2) ∈ R2)
    (hnt : ¬ Terminating R1) : ¬ Terminating R2 := by
  intro hterm2
  apply hnt
  refine WellFounded.intro ?_
  intro x
  exact acc_revStep_of_map f hmap (hterm2.apply (x.map f)) x rfl

/-- Direct transport of non-termination along SRS equality `R1 = R2`. -/
theorem not_terminating_of_srs_eq {k : Nat} {R1 R2 : SRS k}
    (heq : R1 = R2) (hnt : ¬ Terminating R1) : ¬ Terminating R2 := by
  subst heq
  exact hnt

/-- Constructive (choice-free) non-termination from a closed `Plus`-invariant. -/
theorem not_acc_of_invariant {k : Nat} {R : SRS k}
    (Inv : List (Fin k) → Prop)
    (hstep : ∀ w, Inv w → ∃ w', Plus R w w' ∧ Inv w') :
    ∀ w, Acc (fun b a => Plus R a b) w → Inv w → False := by
  intro w hacc
  induction hacc with
  | intro x _ ih =>
      intro hx
      rcases hstep x hx with ⟨y, hxy, hy⟩
      exact ih y hxy hy

theorem not_terminating_of_invariant {k : Nat} {R : SRS k}
    (Inv : List (Fin k) → Prop)
    (w0 : List (Fin k)) (h0 : Inv w0)
    (hstep : ∀ w, Inv w → ∃ w', Plus R w w' ∧ Inv w') :
    ¬ Terminating R := by
  intro hwf
  exact not_acc_of_invariant Inv hstep w0 (acc_of_rev_plus (hwf.apply w0)) h0

/-! ## 2. Constructive Definition of the Adian Prefix-Parser SRS `adianSRS` -/

/-- Terminal symbol `a` (`false`), index `0`. -/
def symA (u v : List Bool) : Fin (2 + u.length + v.length) :=
  ⟨0, by omega⟩

/-- Terminal symbol `b` (`true`), index `1`. -/
def symB (u v : List Bool) : Fin (2 + u.length + v.length) :=
  ⟨1, by omega⟩

/-- Encode a binary letter (`false ↦ a`, `true ↦ b`). -/
def symBool (u v : List Bool) (c : Bool) : Fin (2 + u.length + v.length) :=
  if c then symB u v else symA u v

/-- Encode a binary word into terminal symbols over `Fin (2 + u.length + v.length)`. -/
def encodeWord (u v : List Bool) (w : List Bool) : List (Fin (2 + u.length + v.length)) :=
  w.map (symBool u v)

/-- Non-empty prefix of `u` of length `i + 1` (`0 ≤ i < u.length`), index `2 + i`. -/
def prefU (u v : List Bool) (i : Nat) (hi : i < u.length) : Fin (2 + u.length + v.length) :=
  ⟨2 + i, by omega⟩

/-- Non-empty prefix of `v` of length `j + 1` (`0 ≤ j < v.length`), index `2 + u.length + j`. -/
def prefV (u v : List Bool) (j : Nat) (hj : j < v.length) : Fin (2 + u.length + v.length) :=
  ⟨2 + u.length + j, by omega⟩

/-- Canonical length-1 uppercase symbol for letter `c`:
    equals `prefU 0` when `c == u[0]`, and `prefV 0` otherwise. -/
def capOf (u v : List Bool) (c : Bool) : Fin (2 + u.length + v.length) :=
  if h : 0 < u.length ∧ 0 < v.length then
    if c == u[0]'h.1 then ⟨2, by omega⟩
    else ⟨2 + u.length, by omega⟩
  else
    ⟨0, by omega⟩

/-- Recursive generator of prefix-transition rules for prefixes `0, 1, ..., n - 1` of `w`
    in exact TPDB-ARI order (`a`-rule then `b`-rule at each prefix index). -/
def mkPrefixRulesAux {k : Nat} (w : List Bool)
    (pref : (i : Nat) → i < w.length → Fin k)
    (sA sB cA cB : Fin k) :
    (n : Nat) → n < w.length → List (Rule k)
  | 0, _ => []
  | n + 1, hn =>
      let cur := pref n (Nat.lt_of_succ_lt hn)
      let nxt := pref (n + 1) hn
      let ch := w[n + 1]'hn
      let rA : Rule k :=
        if ch == false then { lhs := [cur, sA], rhs := [nxt] }
        else { lhs := [cur, sA], rhs := [cur, cA] }
      let rB : Rule k :=
        if ch == true then { lhs := [cur, sB], rhs := [nxt] }
        else { lhs := [cur, sB], rhs := [cur, cB] }
      mkPrefixRulesAux w pref sA sB cA cB n (Nat.lt_of_succ_lt hn) ++ [rA, rB]

/-- Exact constructive Adian prefix-parser SRS for binary words `(u, v)`.
    Matches TPDB-ARI `CirponsMitchellSmith_25/no_subst_<u>_<v>.ari` rule-for-rule
    with `2 + u.length + v.length` symbols and `2 * (u.length + v.length) - 2` rules. -/
def adianSRS (u v : List Bool) : SRS (2 + u.length + v.length) :=
  if h : 0 < u.length ∧ 0 < v.length then
    let sA := symA u v
    let sB := symB u v
    let cA := capOf u v false
    let cB := capOf u v true
    let uRules :=
      mkPrefixRulesAux u (prefU u v) sA sB cA cB (u.length - 1) (by omega) ++
      [{ lhs := [prefU u v (u.length - 1) (by omega)], rhs := encodeWord u v v }]
    let vRules :=
      mkPrefixRulesAux v (prefV u v) sA sB cA cB (v.length - 1) (by omega) ++
      [{ lhs := [prefV u v (v.length - 1) (by omega)], rhs := encodeWord u v u }]
    uRules ++ vRules
  else
    []

theorem mkPrefixRulesAux_length {k : Nat} (w : List Bool)
    (pref : (i : Nat) → i < w.length → Fin k)
    (sA sB cA cB : Fin k) (n : Nat) (hn : n < w.length) :
    (mkPrefixRulesAux w pref sA sB cA cB n hn).length = 2 * n := by
  induction n with
  | zero => simp [mkPrefixRulesAux]
  | succ m ih =>
      simp only [mkPrefixRulesAux, List.length_append, List.length_cons, List.length_nil]
      rw [ih]
      omega

theorem adianSRS_length (u v : List Bool) (hu : 0 < u.length) (hv : 0 < v.length) :
    (adianSRS u v).length = 2 * (u.length + v.length) - 2 := by
  simp only [adianSRS, hu, hv, and_self, dite_true, List.length_append, List.length_cons,
    List.length_nil, mkPrefixRulesAux_length]
  omega

/-! ## 3. Rule Membership & Prefix-Absorption Lemmas -/

theorem mem_mkPrefixRulesAux_a {k : Nat} (w : List Bool)
    (pref : (i : Nat) → i < w.length → Fin k)
    (sA sB cA cB : Fin k) {n : Nat} (hn : n < w.length)
    {i : Nat} (hi : i < n) :
    (if (w[i + 1]'(by omega)) == false
      then ({ lhs := [pref i (by omega), sA], rhs := [pref (i + 1) (by omega)] } : Rule k)
      else { lhs := [pref i (by omega), sA], rhs := [pref i (by omega), cA] })
      ∈ mkPrefixRulesAux w pref sA sB cA cB n hn := by
  induction n with
  | zero => omega
  | succ m ih =>
      simp only [mkPrefixRulesAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact Or.inl (ih (Nat.lt_of_succ_lt hn) hlt)
      · subst heq
        exact Or.inr (Or.inl rfl)

theorem mem_mkPrefixRulesAux_b {k : Nat} (w : List Bool)
    (pref : (i : Nat) → i < w.length → Fin k)
    (sA sB cA cB : Fin k) {n : Nat} (hn : n < w.length)
    {i : Nat} (hi : i < n) :
    (if (w[i + 1]'(by omega)) == true
      then ({ lhs := [pref i (by omega), sB], rhs := [pref (i + 1) (by omega)] } : Rule k)
      else { lhs := [pref i (by omega), sB], rhs := [pref i (by omega), cB] })
      ∈ mkPrefixRulesAux w pref sA sB cA cB n hn := by
  induction n with
  | zero => omega
  | succ m ih =>
      simp only [mkPrefixRulesAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact Or.inl (ih (Nat.lt_of_succ_lt hn) hlt)
      · subst heq
        exact Or.inr (Or.inr rfl)

theorem mem_mkPrefixRulesAux_match {k : Nat} (w : List Bool)
    (pref : (i : Nat) → i < w.length → Fin k)
    (sA sB cA cB : Fin k) {n : Nat} (hn : n < w.length)
    {i : Nat} (hi : i < n) (c : Bool) (hc : w[i + 1]'(by omega) = c) :
    ({ lhs := [pref i (by omega), if c then sB else sA],
       rhs := [pref (i + 1) (by omega)] } : Rule k)
      ∈ mkPrefixRulesAux w pref sA sB cA cB n hn := by
  cases c
  · have h := mem_mkPrefixRulesAux_a w pref sA sB cA cB hn hi
    simpa [hc] using h
  · have h := mem_mkPrefixRulesAux_b w pref sA sB cA cB hn hi
    simpa [hc] using h

theorem mem_mkPrefixRulesAux_mismatch {k : Nat} (w : List Bool)
    (pref : (i : Nat) → i < w.length → Fin k)
    (sA sB cA cB : Fin k) {n : Nat} (hn : n < w.length)
    {i : Nat} (hi : i < n) (c : Bool) (hc : w[i + 1]'(by omega) ≠ c) :
    ({ lhs := [pref i (by omega), if c then sB else sA],
       rhs := [pref i (by omega), if c then cB else cA] } : Rule k)
      ∈ mkPrefixRulesAux w pref sA sB cA cB n hn := by
  cases c
  · have h := mem_mkPrefixRulesAux_a w pref sA sB cA cB hn hi
    have hne : (w[i + 1]'(by omega) == false) = false := by
      cases hval : w[i + 1]'(by omega)
      · exact absurd hval hc
      · rfl
    simpa [hne] using h
  · have h := mem_mkPrefixRulesAux_b w pref sA sB cA cB hn hi
    have hne : (w[i + 1]'(by omega) == true) = false := by
      cases hval : w[i + 1]'(by omega)
      · rfl
      · exact absurd hval hc
    simpa [hne] using h

/-- General helper: a rule `r ∈ R` directly gives `Step R r.lhs r.rhs`. -/
theorem step_of_mem {k : Nat} {R : SRS k} {r : Rule k} (hr : r ∈ R) :
    Step R r.lhs r.rhs := by
  have h := Step.mk [] [] r hr
  simpa using h

theorem step_prefU_match (u v : List Bool) (hv : 0 < v.length)
    {i : Nat} (hi : i + 1 < u.length) (c : Bool) (hc : u[i + 1]'hi = c) :
    Step (adianSRS u v)
      [prefU u v i (by omega), symBool u v c]
      [prefU u v (i + 1) hi] := by
  have hu : 0 < u.length := by omega
  have hr : ({ lhs := [prefU u v i (by omega), symBool u v c],
               rhs := [prefU u v (i + 1) hi] } : Rule (2 + u.length + v.length))
            ∈ adianSRS u v := by
    simp only [adianSRS, hu, hv, and_self, dite_true, List.mem_append]
    left; left
    exact mem_mkPrefixRulesAux_match u (prefU u v) (symA u v) (symB u v)
      (capOf u v false) (capOf u v true) (by omega) (by omega) c hc
  exact step_of_mem hr

theorem step_prefU_mismatch (u v : List Bool) (hv : 0 < v.length)
    {i : Nat} (hi : i + 1 < u.length) (c : Bool) (hc : u[i + 1]'hi ≠ c) :
    Step (adianSRS u v)
      [prefU u v i (by omega), symBool u v c]
      [prefU u v i (by omega), capOf u v c] := by
  have hu : 0 < u.length := by omega
  have hcap : (if c then capOf u v true else capOf u v false) = capOf u v c := by
    cases c <;> rfl
  have hr : ({ lhs := [prefU u v i (by omega), symBool u v c],
               rhs := [prefU u v i (by omega), capOf u v c] } : Rule (2 + u.length + v.length))
            ∈ adianSRS u v := by
    rw [← hcap]
    simp only [adianSRS, hu, hv, and_self, dite_true, List.mem_append]
    left; left
    exact mem_mkPrefixRulesAux_mismatch u (prefU u v) (symA u v) (symB u v)
      (capOf u v false) (capOf u v true) (by omega) (by omega) c hc
  exact step_of_mem hr

theorem step_prefU_reduce (u v : List Bool) (hu : 0 < u.length) (hv : 0 < v.length) :
    Step (adianSRS u v)
      [prefU u v (u.length - 1) (by omega)]
      (encodeWord u v v) := by
  have hr : ({ lhs := [prefU u v (u.length - 1) (by omega)],
               rhs := encodeWord u v v } : Rule (2 + u.length + v.length))
            ∈ adianSRS u v := by
    simp [adianSRS, hu, hv]
  exact step_of_mem hr

theorem step_prefV_match (u v : List Bool) (hu : 0 < u.length)
    {j : Nat} (hj : j + 1 < v.length) (c : Bool) (hc : v[j + 1]'hj = c) :
    Step (adianSRS u v)
      [prefV u v j (by omega), symBool u v c]
      [prefV u v (j + 1) hj] := by
  have hv : 0 < v.length := by omega
  have hr : ({ lhs := [prefV u v j (by omega), symBool u v c],
               rhs := [prefV u v (j + 1) hj] } : Rule (2 + u.length + v.length))
            ∈ adianSRS u v := by
    simp only [adianSRS, hu, hv, and_self, dite_true, List.mem_append]
    right; left
    exact mem_mkPrefixRulesAux_match v (prefV u v) (symA u v) (symB u v)
      (capOf u v false) (capOf u v true) (by omega) (by omega) c hc
  exact step_of_mem hr

theorem step_prefV_mismatch (u v : List Bool) (hu : 0 < u.length)
    {j : Nat} (hj : j + 1 < v.length) (c : Bool) (hc : v[j + 1]'hj ≠ c) :
    Step (adianSRS u v)
      [prefV u v j (by omega), symBool u v c]
      [prefV u v j (by omega), capOf u v c] := by
  have hv : 0 < v.length := by omega
  have hcap : (if c then capOf u v true else capOf u v false) = capOf u v c := by
    cases c <;> rfl
  have hr : ({ lhs := [prefV u v j (by omega), symBool u v c],
               rhs := [prefV u v j (by omega), capOf u v c] } : Rule (2 + u.length + v.length))
            ∈ adianSRS u v := by
    rw [← hcap]
    simp only [adianSRS, hu, hv, and_self, dite_true, List.mem_append]
    right; left
    exact mem_mkPrefixRulesAux_mismatch v (prefV u v) (symA u v) (symB u v)
      (capOf u v false) (capOf u v true) (by omega) (by omega) c hc
  exact step_of_mem hr

theorem step_prefV_reduce (u v : List Bool) (hu : 0 < u.length) (hv : 0 < v.length) :
    Step (adianSRS u v)
      [prefV u v (v.length - 1) (by omega)]
      (encodeWord u v u) := by
  have hr : ({ lhs := [prefV u v (v.length - 1) (by omega)],
               rhs := encodeWord u v u } : Rule (2 + u.length + v.length))
            ∈ adianSRS u v := by
    simp [adianSRS, hu, hv]
  exact step_of_mem hr

/-- Helper: indexing at `pref.length` in `pref ++ c :: rest` gives `c`. -/
theorem getElem_append_cons {α : Type} (pref rest : List α) (c : α)
    (h : pref.length < (pref ++ c :: rest).length) :
    (pref ++ c :: rest)[pref.length]'h = c := by
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp

theorem getElem_of_eq_append_cons {α : Type} {w pref rest : List α} {c : α}
    (heq : w = pref ++ c :: rest) (h : pref.length < w.length) :
    w[pref.length]'h = c := by
  subst heq
  exact getElem_append_cons pref rest c h

/-- Multi-step absorption along `u`: if `u = pref ++ mid ++ suf` with `pref ≠ []`, then
    `prefU (pref.length - 1) :: encodeWord mid ->* [prefU (pref.length + mid.length - 1)]`. -/
theorem steps_prefU_absorb (u v : List Bool) (hv : 0 < v.length)
    (pref mid suf : List Bool) (hsplit : u = pref ++ mid ++ suf) (hpref : 0 < pref.length) :
    Steps (adianSRS u v)
      (prefU u v (pref.length - 1) (by rw [hsplit]; simp; omega) :: encodeWord u v mid)
      [prefU u v (pref.length + mid.length - 1) (by rw [hsplit]; simp; omega)] := by
  induction mid generalizing pref with
  | nil =>
      simp only [encodeWord, List.map_nil, List.length_nil, Nat.add_zero]
      exact Steps.refl _
  | cons c cs ih =>
      have hi : (pref.length - 1) + 1 < u.length := by rw [hsplit]; simp; omega
      have hidx : (pref.length - 1) + 1 = pref.length := by omega
      have hsplit1 : u = pref ++ c :: (cs ++ suf) := by
        simpa [List.append_assoc] using hsplit
      have hc : u[(pref.length - 1) + 1]'hi = c := by
        have h1 := getElem_of_eq_append_cons hsplit1 (by omega)
        simpa [hidx] using h1
      have hstep1 := step_prefU_match u v hv hi c hc
      have hctx1 := Step.context [] (encodeWord u v cs) hstep1
      simp only [List.nil_append, List.cons_append] at hctx1
      have hsplit2 : u = (pref ++ [c]) ++ cs ++ suf := by
        simpa [List.append_assoc] using hsplit
      have hrest := ih (pref ++ [c]) hsplit2 (by simp)
      have hEq1 : prefU u v ((pref.length - 1) + 1) hi =
          prefU u v ((pref ++ [c]).length - 1) (by rw [hsplit2]; simp) := by
        apply Fin.ext; simp [prefU]; omega
      have hEq2 : prefU u v ((pref ++ [c]).length + cs.length - 1) (by rw [hsplit2]; simp; omega) =
          prefU u v (pref.length + (c :: cs).length - 1) (by rw [hsplit]; simp; omega) := by
        apply Fin.ext; simp [prefU]
      rw [hEq1] at hctx1
      rw [hEq2] at hrest
      exact Steps.trans (Steps.single hctx1) hrest

/-- Multi-step absorption along `v`: if `v = pref ++ mid ++ suf` with `pref ≠ []`, then
    `prefV (pref.length - 1) :: encodeWord mid ->* [prefV (pref.length + mid.length - 1)]`. -/
theorem steps_prefV_absorb (u v : List Bool) (hu : 0 < u.length)
    (pref mid suf : List Bool) (hsplit : v = pref ++ mid ++ suf) (hpref : 0 < pref.length) :
    Steps (adianSRS u v)
      (prefV u v (pref.length - 1) (by rw [hsplit]; simp; omega) :: encodeWord u v mid)
      [prefV u v (pref.length + mid.length - 1) (by rw [hsplit]; simp; omega)] := by
  induction mid generalizing pref with
  | nil =>
      simp only [encodeWord, List.map_nil, List.length_nil, Nat.add_zero]
      exact Steps.refl _
  | cons c cs ih =>
      have hj : (pref.length - 1) + 1 < v.length := by rw [hsplit]; simp; omega
      have hidx : (pref.length - 1) + 1 = pref.length := by omega
      have hsplit1 : v = pref ++ c :: (cs ++ suf) := by
        simpa [List.append_assoc] using hsplit
      have hc : v[(pref.length - 1) + 1]'hj = c := by
        have h1 := getElem_of_eq_append_cons hsplit1 (by omega)
        simpa [hidx] using h1
      have hstep1 := step_prefV_match u v hu hj c hc
      have hctx1 := Step.context [] (encodeWord u v cs) hstep1
      simp only [List.nil_append, List.cons_append] at hctx1
      have hsplit2 : v = (pref ++ [c]) ++ cs ++ suf := by
        simpa [List.append_assoc] using hsplit
      have hrest := ih (pref ++ [c]) hsplit2 (by simp)
      have hEq1 : prefV u v ((pref.length - 1) + 1) hj =
          prefV u v ((pref ++ [c]).length - 1) (by rw [hsplit2]; simp) := by
        apply Fin.ext; simp [prefV]; omega
      have hEq2 : prefV u v ((pref ++ [c]).length + cs.length - 1) (by rw [hsplit2]; simp; omega) =
          prefV u v (pref.length + (c :: cs).length - 1) (by rw [hsplit]; simp; omega) := by
        apply Fin.ext; simp [prefV]
      rw [hEq1] at hctx1
      rw [hEq2] at hrest
      exact Steps.trans (Steps.single hctx1) hrest

/-- Repeated `B b -> B B` spawning: `B :: b^k ->* B^(k + 1)` whenever `u[0] = false`, `v[1] = false`. -/
theorem steps_B_replicate (u v : List Bool) (hu : 0 < u.length) (hv1 : 1 < v.length)
    (hu0 : u[0]'hu = false) (hv1_eq : v[1]'hv1 = false) :
    ∀ k : Nat,
      Steps (adianSRS u v)
        (prefV u v 0 (by omega) :: List.replicate k (symB u v))
        (List.replicate (k + 1) (prefV u v 0 (by omega))) := by
  intro k
  induction k with
  | zero => exact Steps.refl _
  | succ m ih =>
      have hhv : 0 < v.length := by omega
      have hstep : Step (adianSRS u v)
          [prefV u v 0 hhv, symBool u v true]
          [prefV u v 0 hhv, capOf u v true] :=
        step_prefV_mismatch u v hu hv1 true (by simp [hv1_eq])
      have hcapB : capOf u v true = prefV u v 0 hhv := by
        apply Fin.ext
        simp [capOf, prefV, hu, hhv, hu0]
      rw [hcapB] at hstep
      have hctx1 := Step.context [] (List.replicate m (symB u v)) hstep
      simp only [symBool, ite_true, List.nil_append, List.cons_append] at hctx1
      have hctx2 := Steps.context [prefV u v 0 hhv] [] ih
      simp only [List.append_nil, List.cons_append, List.nil_append] at hctx2
      exact Steps.trans (Steps.single hctx1) hctx2

/-! ## 4. Word Powers & Combinatorics of the General `(s b)^p b^q s = (b s)^p` Family -/

/-- `powWord w n` is the `n`-fold concatenation `w^n`. -/
def powWord {α : Type} (w : List α) : Nat → List α
  | 0 => []
  | n + 1 => w ++ powWord w n

theorem powWord_length {α : Type} (w : List α) (n : Nat) :
    (powWord w n).length = n * w.length := by
  induction n with
  | zero => simp [powWord]
  | succ m ih =>
      simp only [powWord, List.length_append, ih, Nat.succ_mul]
      omega

theorem powWord_add {α : Type} (w : List α) (a b : Nat) :
    powWord w (a + b) = powWord w a ++ powWord w b := by
  induction a with
  | zero => simp [powWord]
  | succ m ih =>
      rw [Nat.succ_add]
      simp [powWord, ih, List.append_assoc]

theorem powWord_succ_right {α : Type} (w : List α) (n : Nat) :
    powWord w (n + 1) = powWord w n ++ w := by
  have h := powWord_add w n 1
  simpa [powWord] using h

theorem powWord_split {α : Type} (w : List α) {n a b : Nat} (h : a + b = n) :
    powWord w n = powWord w a ++ powWord w b := by
  subst h
  exact powWord_add w a b

theorem replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

theorem replicate_split {α : Type} {n a b : Nat} (h : a + b = n) (x : α) :
    List.replicate n x = List.replicate a x ++ List.replicate b x := by
  subst h
  exact replicate_add a b x

theorem powWord_shift {α : Type} (s : List α) (b : α) (n : Nat) :
    powWord (s ++ [b]) n ++ s = s ++ powWord (b :: s) n := by
  induction n with
  | zero => simp [powWord]
  | succ m ih =>
      simp only [powWord]
      calc
        (s ++ [b]) ++ powWord (s ++ [b]) m ++ s
            = s ++ [b] ++ (powWord (s ++ [b]) m ++ s) := by simp [List.append_assoc]
        _   = s ++ [b] ++ (s ++ powWord (b :: s) m) := by rw [ih]
        _   = s ++ ((b :: s) ++ powWord (b :: s) m) := by simp [List.append_assoc]

theorem flatMap_shift {α : Type} (z : List α) (f : Nat → List α) (L : List Nat) :
    L.flatMap (fun j => z ++ f j) ++ z = z ++ L.flatMap (fun j => f j ++ z) := by
  induction L with
  | nil => simp
  | cons j js ih =>
      simp only [List.flatMap_cons]
      calc
        (z ++ f j) ++ js.flatMap (fun j => z ++ f j) ++ z
            = z ++ f j ++ (js.flatMap (fun j => z ++ f j) ++ z) := by simp [List.append_assoc]
        _   = z ++ f j ++ (z ++ js.flatMap (fun j => f j ++ z)) := by rw [ih]
        _   = z ++ ((f j ++ z) ++ js.flatMap (fun j => f j ++ z)) := by simp [List.append_assoc]

/-- General infinite-family word `u(s, p, q) = (s ++ [b])^p ++ b^q ++ s`. -/
def adianWordU (s : List Bool) (p q : Nat) : List Bool :=
  powWord (s ++ [true]) p ++ List.replicate q true ++ s

/-- General infinite-family word `v(s, p) = (b :: s)^p`. -/
def adianWordV (s : List Bool) (p : Nat) : List Bool :=
  powWord (true :: s) p

/-- Canonical `(ab)^p b^q a` specialization (`s = [a]`). -/
def abpqWordU (p q : Nat) : List Bool :=
  adianWordU [false] p q

/-- Canonical `(ba)^p` specialization (`s = [a]`). -/
def abpqWordV (p : Nat) : List Bool :=
  adianWordV [false] p

theorem adianWordU_length (s : List Bool) (p q : Nat) :
    (adianWordU s p q).length = p * (s.length + 1) + q + s.length := by
  simp only [adianWordU, List.length_append, powWord_length, List.length_cons,
    List.length_nil, List.length_replicate]

theorem adianWordV_length (s : List Bool) (p : Nat) :
    (adianWordV s p).length = p * (s.length + 1) := by
  simp only [adianWordV, powWord_length, List.length_cons]

theorem abpqWordU_length (p q : Nat) :
    (abpqWordU p q).length = 2 * p + q + 1 := by
  simp only [abpqWordU, adianWordU_length, List.length_cons, List.length_nil]
  omega

theorem abpqWordV_length (p : Nat) :
    (abpqWordV p).length = 2 * p := by
  simp only [abpqWordV, adianWordV_length, List.length_cons, List.length_nil]
  omega

theorem adianSRS_abpq_length (p q : Nat) (hp : 1 ≤ p) :
    (adianSRS (abpqWordU p q) (abpqWordV p)).length = 8 * p + 2 * q := by
  have hu : 0 < (abpqWordU p q).length := by rw [abpqWordU_length]; omega
  have hv : 0 < (abpqWordV p).length := by rw [abpqWordV_length]; omega
  rw [adianSRS_length _ _ hu hv, abpqWordU_length, abpqWordV_length]
  omega

/-! ## 5. The `Chain` Glider Invariant -/

/-- Structural glider invariant `Chain k L`:
    `L` contains `0, 1, ..., k` in left-to-right order with every prefix before `m` bounded by `m - 1`. -/
inductive Chain : Nat → List Nat → Prop where
  | zero (rest : List Nat) : Chain 0 (0 :: rest)
  | succ {k : Nat} (A B : List Nat)
      (hle : ∀ j ∈ A, j ≤ k)
      (hA : Chain k A) :
      Chain (k + 1) (A ++ (k + 1) :: B)

/-- One macro-cycle transformation on the index list `L`:
    each `j ∈ L` expands to `0^(q - 1)` followed by `j + 1`. -/
def stepList (q : Nat) (L : List Nat) : List Nat :=
  L.flatMap (fun j => List.replicate (q - 1) 0 ++ [j + 1])

theorem stepList_append (q : Nat) (A B : List Nat) :
    stepList q (A ++ B) = stepList q A ++ stepList q B :=
  List.flatMap_append

theorem stepList_le {q k : Nat} {A : List Nat} (hle : ∀ j ∈ A, j ≤ k) :
    ∀ j ∈ stepList q A, j ≤ k + 1 := by
  intro j hj
  simp only [stepList, List.mem_flatMap, List.mem_append, List.mem_replicate,
    List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with ⟨a, ha, ⟨_, h0⟩ | h1⟩
  · omega
  · have := hle a ha
    omega

theorem chain_stepList {q : Nat} (hq : 2 ≤ q) :
    ∀ {k : Nat} {A : List Nat} (C : List Nat),
      Chain k A → Chain (k + 1) (stepList q A ++ C) := by
  intro k A C hA
  induction hA generalizing C with
  | zero rest =>
      have hq1 : q - 1 = (q - 2) + 1 := by omega
      have hEq : stepList q (0 :: rest) ++ C =
          List.replicate (q - 1) 0 ++ 1 :: (stepList q rest ++ C) := by
        simp [stepList, List.append_assoc]
      rw [hEq]
      refine Chain.succ (List.replicate (q - 1) 0) (stepList q rest ++ C) ?_ ?_
      · intro j hj
        rw [List.mem_replicate] at hj
        omega
      · rw [hq1]
        exact Chain.zero (List.replicate (q - 2) 0)
  | @succ m A B hle hAm ih =>
      have hEq : stepList q (A ++ (m + 1) :: B) ++ C =
          (stepList q A ++ List.replicate (q - 1) 0) ++ (m + 2) :: (stepList q B ++ C) := by
        simp [stepList, List.append_assoc]
      rw [hEq]
      refine Chain.succ (stepList q A ++ List.replicate (q - 1) 0) (stepList q B ++ C) ?_ ?_
      · intro j hj
        rw [List.mem_append] at hj
        rcases hj with h1 | h2
        · exact stepList_le hle j h1
        · rw [List.mem_replicate] at h2
          omega
      · exact ih (List.replicate (q - 1) 0)

theorem chain_range : ∀ k : Nat, Chain k (List.range (k + 1)) := by
  intro k
  induction k with
  | zero =>
      exact Chain.zero []
  | succ m ih =>
      rw [List.range_succ]
      refine Chain.succ (List.range (m + 1)) [] ?_ ih
      intro j hj
      rw [List.mem_range] at hj
      omega

/-! ## 6. General Word-Combinatorial Infinite-Family Non-Termination Proof -/

section GeneralFamily

variable (t : List Bool) (p q : Nat)

private abbrev sWord (t : List Bool) : List Bool := false :: t
private abbrev uWord (t : List Bool) (p q : Nat) : List Bool := adianWordU (false :: t) p q
private abbrev vWord (t : List Bool) (p : Nat) : List Bool := adianWordV (false :: t) p
private abbrev xWord (t : List Bool) (p : Nat) : List Bool :=
  (false :: t) ++ powWord (true :: false :: t) (p - 1)
private abbrev zWord (t : List Bool) (q : Nat) : List Bool :=
  List.replicate (q + 1) true ++ (false :: t)

private theorem uWord_length (t : List Bool) (p q : Nat) :
    (uWord t p q).length = p * (t.length + 2) + q + (t.length + 1) := by
  simp only [uWord, adianWordU, List.length_append, powWord_length, List.length_cons,
    List.length_nil, List.length_replicate]

private theorem vWord_length (t : List Bool) (p : Nat) :
    (vWord t p).length = p * (t.length + 2) := by
  simp [vWord, adianWordV, powWord_length]

private theorem uWord_eq_xz (hp : 2 ≤ p) :
    uWord t p q = xWord t p ++ zWord t q := by
  have hp1 : powWord ((false :: t) ++ [true]) p =
      powWord ((false :: t) ++ [true]) (p - 1) ++ ((false :: t) ++ [true]) := by
    simpa [powWord] using powWord_split ((false :: t) ++ [true]) (a := p - 1) (b := 1) (by omega)
  unfold uWord adianWordU xWord zWord
  rw [hp1]
  have hsh := powWord_shift (false :: t) true (p - 1)
  have hrep : [true] ++ List.replicate q true = List.replicate (q + 1) true := by
    simp [List.replicate_succ]
  calc
    (powWord ((false :: t) ++ [true]) (p - 1) ++ ((false :: t) ++ [true])) ++
        List.replicate q true ++ (false :: t)
        = (powWord ((false :: t) ++ [true]) (p - 1) ++ (false :: t)) ++
            (([true] ++ List.replicate q true) ++ (false :: t)) := by simp [List.append_assoc]
    _   = ((false :: t) ++ powWord (true :: false :: t) (p - 1)) ++
            (List.replicate (q + 1) true ++ (false :: t)) := by rw [hsh, hrep]

private theorem vWord_eq_bx (hp : 2 ≤ p) :
    vWord t p = [true] ++ xWord t p := by
  have hp1 : powWord (true :: false :: t) p =
      powWord (true :: false :: t) 1 ++ powWord (true :: false :: t) (p - 1) :=
    powWord_split (true :: false :: t) (a := 1) (b := p - 1) (by omega)
  unfold vWord adianWordV xWord
  rw [hp1]
  simp [powWord]

private theorem uWord_get0 (hp : 2 ≤ p) :
    (uWord t p q)[0]'(by rw [uWord_length]; omega) = false := by
  have hxz := uWord_eq_xz t p q hp
  have h : uWord t p q = [] ++ false :: (t ++ powWord (true :: false :: t) (p - 1) ++ zWord t q) := by
    simpa [xWord, List.append_assoc] using hxz
  exact getElem_of_eq_append_cons h (by simp [uWord_length]; omega)

private theorem vWord_get1 (hp : 2 ≤ p) :
    (vWord t p)[1]'(by rw [vWord_length]; have : 2 * 2 ≤ p * (t.length + 2) := Nat.mul_le_mul hp (by omega); omega) = false := by
  have hbx := vWord_eq_bx t p hp
  have h : vWord t p = [true] ++ false :: (t ++ powWord (true :: false :: t) (p - 1)) := by
    simpa [xWord, List.append_assoc] using hbx
  exact getElem_of_eq_append_cons h (by simp [vWord_length]; have : 2 * 2 ≤ p * (t.length + 2) := Nat.mul_le_mul hp (by omega); omega)

/-- Key `v`-prefix symbol `S_j = prefV((b :: s)^j ++ [b])` at index `j * (t.length + 2)`. -/
private def symS (t : List Bool) (p q : Nat) (j : Nat) (hj : j < p) :
    Fin (2 + (uWord t p q).length + (vWord t p).length) :=
  prefV (uWord t p q) (vWord t p) (j * (t.length + 2)) (by
    rw [vWord_length]
    have h1 : (j + 1) * (t.length + 2) ≤ p * (t.length + 2) :=
      Nat.mul_le_mul_right _ hj
    have h2 : j * (t.length + 2) < (j + 1) * (t.length + 2) := by
      rw [Nat.succ_mul]; omega
    exact Nat.lt_of_lt_of_le h2 h1)

/-- Full `v`-symbol `V = (B · S)^p`. -/
private def symV (t : List Bool) (p q : Nat) (hp : 2 ≤ p) :
    Fin (2 + (uWord t p q).length + (vWord t p).length) :=
  prefV (uWord t p q) (vWord t p) ((vWord t p).length - 1) (by
    rw [vWord_length]
    have : 2 * 2 ≤ p * (t.length + 2) := Nat.mul_le_mul hp (by omega)
    omega)

/-- First `u`-block prefix `P_1 = prefU(s ++ [b])` at index `t.length + 1`. -/
private def symP1 (t : List Bool) (p q : Nat) (hp : 2 ≤ p) :
    Fin (2 + (uWord t p q).length + (vWord t p).length) :=
  prefU (uWord t p q) (vWord t p) (t.length + 1) (by
    rw [uWord_length]
    have : 2 * (t.length + 2) ≤ p * (t.length + 2) := Nat.mul_le_mul_right _ hp
    omega)

/-- `p`-block `u`-prefix `P_p = prefU((s ++ [b])^p)` at index `p * (t.length + 2) - 1`. -/
private def symPp (t : List Bool) (p q : Nat) (hp : 2 ≤ p) :
    Fin (2 + (uWord t p q).length + (vWord t p).length) :=
  prefU (uWord t p q) (vWord t p) (p * (t.length + 2) - 1) (by
    rw [uWord_length]
    have : 2 * (t.length + 2) ≤ p * (t.length + 2) := Nat.mul_le_mul_right _ hp
    omega)

/-- Lemma 1: `V -> x ++ z`. -/
private theorem step_V_fire (hp : 2 ≤ p) :
    Step (adianSRS (uWord t p q) (vWord t p))
      [symV t p q hp]
      (encodeWord (uWord t p q) (vWord t p) (xWord t p) ++
       encodeWord (uWord t p q) (vWord t p) (zWord t q)) := by
  have hu : 0 < (uWord t p q).length := by rw [uWord_length]; omega
  have hv : 0 < (vWord t p).length := by
    rw [vWord_length]
    have : 2 * 2 ≤ p * (t.length + 2) := Nat.mul_le_mul hp (by omega)
    omega
  have h := step_prefV_reduce (uWord t p q) (vWord t p) hu hv
  have henc : encodeWord (uWord t p q) (vWord t p) (uWord t p q) =
      encodeWord (uWord t p q) (vWord t p) (xWord t p) ++
      encodeWord (uWord t p q) (vWord t p) (zWord t q) := by
    rw [uWord_eq_xz t p q hp]
    simp [encodeWord, List.map_append]
  rw [henc] at h
  exact h

/-- Lemma 2: For any `j < p`, `S_j :: encode(x) ->+ encode(x) ++ encode(z) ++ encode((b::s)^j)`. -/
private theorem plus_Sj_x (hp : 2 ≤ p) {j : Nat} (hj : j < p) :
    Plus (adianSRS (uWord t p q) (vWord t p))
      (symS t p q j hj :: encodeWord (uWord t p q) (vWord t p) (xWord t p))
      (encodeWord (uWord t p q) (vWord t p) (xWord t p) ++
       encodeWord (uWord t p q) (vWord t p) (zWord t q) ++
       encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) j)) := by
  have hu : 0 < (uWord t p q).length := by rw [uWord_length]; omega
  let pref := powWord (true :: false :: t) j ++ [true]
  let mid := (false :: t) ++ powWord (true :: false :: t) (p - 1 - j)
  have hsplitV : vWord t p = pref ++ mid ++ [] := by
    have hpEq : powWord (true :: false :: t) p =
        powWord (true :: false :: t) j ++
        (powWord (true :: false :: t) 1 ++ powWord (true :: false :: t) (p - 1 - j)) := by
      rw [powWord_split (true :: false :: t) (a := j) (b := 1 + (p - 1 - j)) (by omega)]
      rw [powWord_add]
    unfold vWord adianWordV pref mid
    rw [hpEq]
    simp [powWord, List.append_assoc]
  have hsplitX : xWord t p = mid ++ powWord (true :: false :: t) j := by
    have hpEq : powWord (true :: false :: t) (p - 1) =
        powWord (true :: false :: t) (p - 1 - j) ++ powWord (true :: false :: t) j :=
      powWord_split (true :: false :: t) (a := p - 1 - j) (b := j) (by omega)
    unfold xWord mid
    rw [hpEq]
    simp [List.append_assoc]
  have habs := steps_prefV_absorb (uWord t p q) (vWord t p) hu pref mid [] hsplitV (by simp [pref])
  have hEqStart : prefV (uWord t p q) (vWord t p) (pref.length - 1) (by rw [hsplitV]; simp [pref, mid]) =
      symS t p q j hj := by
    apply Fin.ext
    simp [prefV, symS, pref, powWord_length]
  have hEqEnd : prefV (uWord t p q) (vWord t p) (pref.length + mid.length - 1) (by rw [hsplitV]; simp [pref, mid]; omega) =
      symV t p q hp := by
    apply Fin.ext
    simp only [prefV, symV]
    have hlen : pref.length + mid.length = (vWord t p).length := by
      rw [hsplitV]; simp
    omega
  rw [hEqStart, hEqEnd] at habs
  have hctxAbs := Steps.context [] (encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) j)) habs
  have hLHS :
      [] ++ (symS t p q j hj :: encodeWord (uWord t p q) (vWord t p) mid) ++
        encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) j) =
      symS t p q j hj :: encodeWord (uWord t p q) (vWord t p) (xWord t p) := by
    rw [hsplitX]
    simp [encodeWord, List.map_append]
  rw [hLHS] at hctxAbs
  simp only [List.nil_append, List.singleton_append] at hctxAbs
  have hfire := Step.context [] (encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) j)) (step_V_fire t p q hp)
  simp only [List.nil_append, List.singleton_append] at hfire
  exact Steps.snoc_plus hctxAbs hfire

/-- Sweep `x` left through any list of `S`-indices `L` (with `∀ j ∈ L, j < p`). -/
private def encodeSList (t : List Bool) (p q : Nat) (hp : 2 ≤ p) (L : List Nat) :
    List (Fin (2 + (uWord t p q).length + (vWord t p).length)) :=
  L.map (fun j => if hj : j < p then symS t p q j hj else symS t p q 0 (by omega))

private theorem steps_sweep_x (hp : 2 ≤ p) (L : List Nat) (hL : ∀ j ∈ L, j < p) :
    Steps (adianSRS (uWord t p q) (vWord t p))
      (encodeSList t p q hp L ++ encodeWord (uWord t p q) (vWord t p) (xWord t p))
      (encodeWord (uWord t p q) (vWord t p) (xWord t p) ++
       L.flatMap (fun j =>
         encodeWord (uWord t p q) (vWord t p) (zWord t q) ++
         encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) j))) := by
  induction L with
  | nil =>
      simp [encodeSList]
      exact Steps.refl _
  | cons j js ih =>
      have hj : j < p := hL j (by simp)
      have hjs : ∀ k ∈ js, k < p := fun k hk => hL k (by simp [hk])
      have h1 := Steps.context [symS t p q j hj] [] (ih hjs)
      simp only [List.append_nil, List.singleton_append] at h1
      have h2 := Plus.context []
        (js.flatMap (fun k =>
          encodeWord (uWord t p q) (vWord t p) (zWord t q) ++
          encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) k)))
        (plus_Sj_x t p q hp hj)
      have hstart :
          encodeSList t p q hp (j :: js) ++ encodeWord (uWord t p q) (vWord t p) (xWord t p) =
          symS t p q j hj :: (encodeSList t p q hp js ++ encodeWord (uWord t p q) (vWord t p) (xWord t p)) := by
        simp [encodeSList, hj]
      rw [hstart]
      simp only [List.nil_append, List.cons_append] at h2
      have h2' : Steps (adianSRS (uWord t p q) (vWord t p))
          (symS t p q j hj :: (encodeWord (uWord t p q) (vWord t p) (xWord t p) ++
            js.flatMap (fun k =>
              encodeWord (uWord t p q) (vWord t p) (zWord t q) ++
              encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) k))))
          (encodeWord (uWord t p q) (vWord t p) (xWord t p) ++
            (j :: js).flatMap (fun k =>
              encodeWord (uWord t p q) (vWord t p) (zWord t q) ++
              encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) k))) := by
        simpa [List.flatMap_cons, List.append_assoc] using h2.toSteps
      exact Steps.trans h1 h2'

/-- Lemma 3: `P1 :: encode(x) ++ encode(z) ->* [Pp, P1] ++ B^q ++ encode(s)`. -/
private theorem steps_P1_xz (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Steps (adianSRS (uWord t p q) (vWord t p))
      (symP1 t p q hp ::
        (encodeWord (uWord t p q) (vWord t p) (xWord t p) ++
         encodeWord (uWord t p q) (vWord t p) (zWord t q)))
      ([symPp t p q hp, symP1 t p q hp] ++
       List.replicate q (symS t p q 0 (by omega)) ++
       encodeWord (uWord t p q) (vWord t p) (false :: t)) := by
  have hu : 0 < (uWord t p q).length := by rw [uWord_length]; omega
  have hv : 0 < (vWord t p).length := by
    rw [vWord_length]
    have : 2 * 2 ≤ p * (t.length + 2) := Nat.mul_le_mul hp (by omega)
    omega
  have hv1 : 1 < (vWord t p).length := by
    rw [vWord_length]
    have : 2 * 2 ≤ p * (t.length + 2) := Nat.mul_le_mul hp (by omega)
    omega
  have hu0 := uWord_get0 t p q hp
  have hv1_eq := vWord_get1 t p hp
  have hcapA : capOf (uWord t p q) (vWord t p) false = prefU (uWord t p q) (vWord t p) 0 hu := by
    apply Fin.ext; simp [capOf, prefU, hu, hv, hu0]
  have hcapB : capOf (uWord t p q) (vWord t p) true = symS t p q 0 (by omega) := by
    apply Fin.ext; simp [capOf, symS, prefV, hu, hv, hu0]
  -- Substep 3a: P1 absorbs (s ++ [b])^(p - 1) to reach Pp
  let pref1 := (false :: t) ++ [true]
  let mid1 := powWord ((false :: t) ++ [true]) (p - 1)
  let suf1 := List.replicate q true ++ (false :: t)
  have hsplitU1 : uWord t p q = pref1 ++ mid1 ++ suf1 := by
    have hpEq : powWord ((false :: t) ++ [true]) p =
        powWord ((false :: t) ++ [true]) 1 ++ powWord ((false :: t) ++ [true]) (p - 1) :=
      powWord_split ((false :: t) ++ [true]) (a := 1) (b := p - 1) (by omega)
    unfold uWord adianWordU pref1 mid1 suf1
    rw [hpEq]
    simp [powWord, List.append_assoc]
  have hxEq : xWord t p = mid1 ++ (false :: t) := by
    unfold xWord mid1
    exact (powWord_shift (false :: t) true (p - 1)).symm
  have habs1 := steps_prefU_absorb (uWord t p q) (vWord t p) hv pref1 mid1 suf1 hsplitU1 (by simp [pref1])
  have hP1eq : prefU (uWord t p q) (vWord t p) (pref1.length - 1) (by rw [hsplitU1]; simp [pref1]) =
      symP1 t p q hp := by
    apply Fin.ext; simp [prefU, symP1, pref1]
  have hPpeq : prefU (uWord t p q) (vWord t p) (pref1.length + mid1.length - 1) (by rw [hsplitU1]; simp [pref1, suf1]; omega) =
      symPp t p q hp := by
    apply Fin.ext
    simp only [prefU, symPp, pref1, mid1, List.length_append, List.length_cons, List.length_nil,
      powWord_length]
    have h2 : t.length + 1 + 1 = t.length + 2 := by omega
    rw [h2]
    have hmul : (p - 1) * (t.length + 2) + (t.length + 2) = p * (t.length + 2) := by
      have : (p - 1).succ = p := by omega
      rw [← Nat.succ_mul, this]
    omega
  rw [hP1eq, hPpeq] at habs1
  have htail1 : encodeWord (uWord t p q) (vWord t p) (false :: t) ++
      encodeWord (uWord t p q) (vWord t p) (zWord t q) =
      symBool (uWord t p q) (vWord t p) false ::
        (encodeWord (uWord t p q) (vWord t p) (t ++ [true]) ++
         symBool (uWord t p q) (vWord t p) true ::
         (List.replicate (q - 1) (symB (uWord t p q) (vWord t p)) ++
          encodeWord (uWord t p q) (vWord t p) (false :: t))) := by
    have hrepZ : List.replicate (q + 1) true = [true] ++ ([true] ++ List.replicate (q - 1) true) := by
      rw [replicate_split (a := 1) (b := 1 + (q - 1)) (by omega)]
      rw [replicate_add 1 (q - 1)]
      simp
    unfold zWord
    rw [hrepZ]
    simp only [encodeWord, List.map_append, List.map_cons, List.map_nil,
      List.map_replicate, symBool, ite_true, List.append_assoc, List.cons_append, List.nil_append]
  have hstep3a : Steps (adianSRS (uWord t p q) (vWord t p))
      (symP1 t p q hp ::
        (encodeWord (uWord t p q) (vWord t p) (xWord t p) ++
         encodeWord (uWord t p q) (vWord t p) (zWord t q)))
      (symPp t p q hp ::
        (encodeWord (uWord t p q) (vWord t p) (false :: t) ++
         encodeWord (uWord t p q) (vWord t p) (zWord t q))) := by
    rw [hxEq]
    have hc := Steps.context []
      (encodeWord (uWord t p q) (vWord t p) (false :: t) ++
       encodeWord (uWord t p q) (vWord t p) (zWord t q)) habs1
    simpa [encodeWord, List.map_append, List.append_assoc] using hc
  -- Substep 3b: Pp mismatches on `a` (false) -> [Pp, A]
  have hU_at_Pp : (uWord t p q)[(p * (t.length + 2) - 1) + 1]'(by
      rw [uWord_length]; have : 2 * (t.length + 2) ≤ p * (t.length + 2) := Nat.mul_le_mul_right _ hp; omega) = true := by
    have hsp : uWord t p q = powWord ((false :: t) ++ [true]) p ++ true :: (List.replicate (q - 1) true ++ (false :: t)) := by
      have hqEq : List.replicate q true = [true] ++ List.replicate (q - 1) true := by
        simpa using replicate_split (a := 1) (b := q - 1) (by omega) true
      unfold uWord adianWordU
      rw [hqEq]
      simp [List.append_assoc]
    have hlen : (powWord ((false :: t) ++ [true]) p).length = (p * (t.length + 2) - 1) + 1 := by
      simp only [powWord_length, List.length_append, List.length_cons, List.length_nil]
      have h2 : t.length + 1 + 1 = t.length + 2 := by omega
      rw [h2]
      have : 2 * (t.length + 2) ≤ p * (t.length + 2) := Nat.mul_le_mul_right _ hp
      omega
    have hget := getElem_of_eq_append_cons hsp (by rw [hlen, uWord_length]; have : 2 * (t.length + 2) ≤ p * (t.length + 2) := Nat.mul_le_mul_right _ hp; omega)
    simpa only [hlen] using hget
  have hmis3b := step_prefU_mismatch (uWord t p q) (vWord t p) hv
    (i := p * (t.length + 2) - 1) (by rw [uWord_length]; have : 2 * (t.length + 2) ≤ p * (t.length + 2) := Nat.mul_le_mul_right _ hp; omega)
    false (by simp [hU_at_Pp])
  rw [hcapA] at hmis3b
  have hstep3b := Step.context []
    (encodeWord (uWord t p q) (vWord t p) (t ++ [true]) ++
     symBool (uWord t p q) (vWord t p) true ::
     (List.replicate (q - 1) (symB (uWord t p q) (vWord t p)) ++
      encodeWord (uWord t p q) (vWord t p) (false :: t))) hmis3b
  -- Substep 3c: A absorbs `t ++ [true]` to reach P1
  have hsplitU2 : uWord t p q = [false] ++ (t ++ [true]) ++ (mid1 ++ suf1) := by
    simpa [pref1, List.append_assoc] using hsplitU1
  have habs2 := steps_prefU_absorb (uWord t p q) (vWord t p) hv [false] (t ++ [true]) (mid1 ++ suf1) hsplitU2 (by simp)
  have hAeq : prefU (uWord t p q) (vWord t p) ([false].length - 1) (by rw [hsplitU2]; simp) =
      prefU (uWord t p q) (vWord t p) 0 hu := by
    apply Fin.ext; simp [prefU]
  have hP1eq2 : prefU (uWord t p q) (vWord t p) ([false].length + (t ++ [true]).length - 1) (by rw [hsplitU2]; simp [suf1]) =
      symP1 t p q hp := by
    apply Fin.ext; simp [prefU, symP1]
  rw [hAeq, hP1eq2] at habs2
  have hstep3c := Steps.context [symPp t p q hp]
    (symBool (uWord t p q) (vWord t p) true ::
     (List.replicate (q - 1) (symB (uWord t p q) (vWord t p)) ++
      encodeWord (uWord t p q) (vWord t p) (false :: t))) habs2
  -- Substep 3d: P1 mismatches on `b` (true) -> [P1, B]
  have hU_at_P1 : (uWord t p q)[(t.length + 1) + 1]'(by
      rw [uWord_length]; have : 2 * (t.length + 2) ≤ p * (t.length + 2) := Nat.mul_le_mul_right _ hp; omega) = false := by
    have hsp : uWord t p q = ((false :: t) ++ [true]) ++ false ::
        (t ++ [true] ++ powWord ((false :: t) ++ [true]) (p - 2) ++ suf1) := by
      have hpEq : powWord ((false :: t) ++ [true]) p =
          powWord ((false :: t) ++ [true]) 1 ++
          (powWord ((false :: t) ++ [true]) 1 ++ powWord ((false :: t) ++ [true]) (p - 2)) := by
        rw [powWord_split ((false :: t) ++ [true]) (a := 1) (b := 1 + (p - 2)) (by omega)]
        rw [powWord_add]
      unfold uWord adianWordU suf1
      rw [hpEq]
      simp [powWord, List.append_assoc]
    have hlen : ((false :: t) ++ [true]).length = (t.length + 1) + 1 := by simp
    have hget := getElem_of_eq_append_cons hsp (by rw [hlen, uWord_length]; have : 2 * (t.length + 2) ≤ p * (t.length + 2) := Nat.mul_le_mul_right _ hp; omega)
    simpa only [hlen] using hget
  have hmis3d := step_prefU_mismatch (uWord t p q) (vWord t p) hv
    (i := t.length + 1) (by rw [uWord_length]; have : 2 * (t.length + 2) ≤ p * (t.length + 2) := Nat.mul_le_mul_right _ hp; omega)
    true (by simp [hU_at_P1])
  rw [hcapB] at hmis3d
  have hstep3d := Step.context [symPp t p q hp]
    (List.replicate (q - 1) (symB (uWord t p q) (vWord t p)) ++
     encodeWord (uWord t p q) (vWord t p) (false :: t)) hmis3d
  -- Substep 3e: B absorbs b^(q - 1) -> B^q
  have hrepB := steps_B_replicate (uWord t p q) (vWord t p) hu hv1 hu0 hv1_eq (q - 1)
  have hBeq : prefV (uWord t p q) (vWord t p) 0 (by omega) = symS t p q 0 (by omega) := by
    apply Fin.ext; simp [prefV, symS]
  have hqSub : (q - 1) + 1 = q := by omega
  rw [hBeq, hqSub] at hrepB
  have hstep3e := Steps.context [symPp t p q hp, symP1 t p q hp]
    (encodeWord (uWord t p q) (vWord t p) (false :: t)) hrepB
  -- Combine substeps 3a -> 3b -> 3c -> 3d -> 3e
  rw [htail1] at hstep3a
  simp only [symPp, symP1, List.nil_append, List.cons_append] at hstep3b hstep3c hstep3d hstep3e ⊢
  exact Steps.trans hstep3a
    (Steps.trans (Steps.single hstep3b)
      (Steps.trans hstep3c
        (Steps.trans (Steps.single hstep3d) hstep3e)))

/-- Lemma 4a: For any `j < p - 1`,
    `B^q ++ encode(s) ++ encode((b::s)^j) ++ encode(z) ->* B^(q - 1) ++ [S_{j + 1}] ++ B^q ++ encode(s)`. -/
private theorem steps_B_step_lt (hp : 2 ≤ p) (hq : 2 ≤ q) {j : Nat} (hj : j + 1 < p) :
    Steps (adianSRS (uWord t p q) (vWord t p))
      (List.replicate q (symS t p q 0 (by omega)) ++
       encodeWord (uWord t p q) (vWord t p) (false :: t) ++
       encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) j) ++
       encodeWord (uWord t p q) (vWord t p) (zWord t q))
      (List.replicate (q - 1) (symS t p q 0 (by omega)) ++
       [symS t p q (j + 1) hj] ++
       List.replicate q (symS t p q 0 (by omega)) ++
       encodeWord (uWord t p q) (vWord t p) (false :: t)) := by
  have hu : 0 < (uWord t p q).length := by rw [uWord_length]; omega
  have hv : 0 < (vWord t p).length := by
    rw [vWord_length]
    have : 2 * 2 ≤ p * (t.length + 2) := Nat.mul_le_mul hp (by omega)
    omega
  have hv1 : 1 < (vWord t p).length := by
    rw [vWord_length]
    have : 2 * 2 ≤ p * (t.length + 2) := Nat.mul_le_mul hp (by omega)
    omega
  have hu0 := uWord_get0 t p q hp
  have hv1_eq := vWord_get1 t p hp
  have hcapB : capOf (uWord t p q) (vWord t p) true = symS t p q 0 (by omega) := by
    apply Fin.ext; simp [capOf, symS, prefV, hu, hv, hu0]
  -- Split B^q = B^(q - 1) ++ [B]
  have hBq : List.replicate q (symS t p q 0 (by omega)) =
      List.replicate (q - 1) (symS t p q 0 (by omega)) ++ [symS t p q 0 (by omega)] := by
    simpa using replicate_split (a := q - 1) (b := 1) (by omega) (symS t p q 0 (by omega))
  -- Substep 4a-1: B absorbs `s ++ (b::s)^j ++ [true]` to reach `S_{j + 1}`
  let mid := (false :: t) ++ powWord (true :: false :: t) j ++ [true]
  let suf := (false :: t) ++ powWord (true :: false :: t) (p - 2 - j)
  have hsplitV : vWord t p = [true] ++ mid ++ suf := by
    have hpEq : powWord (true :: false :: t) p =
        (powWord (true :: false :: t) 1 ++ powWord (true :: false :: t) j) ++
        (powWord (true :: false :: t) 1 ++ powWord (true :: false :: t) (p - 2 - j)) := by
      rw [powWord_split (true :: false :: t) (a := 1 + j) (b := 1 + (p - 2 - j)) (by omega)]
      rw [powWord_add, powWord_add]
    unfold vWord adianWordV mid suf
    rw [hpEq]
    simp [powWord, List.append_assoc]
  have habs := steps_prefV_absorb (uWord t p q) (vWord t p) hu [true] mid suf hsplitV (by simp)
  have hStartEq : prefV (uWord t p q) (vWord t p) ([true].length - 1) (by rw [hsplitV]; simp) =
      symS t p q 0 (by omega) := by
    apply Fin.ext; simp [prefV, symS]
  have hEndEq : prefV (uWord t p q) (vWord t p) ([true].length + mid.length - 1) (by rw [hsplitV]; simp [mid, suf]; omega) =
      symS t p q (j + 1) hj := by
    apply Fin.ext
    simp only [prefV, symS, mid, List.length_append, List.length_cons, List.length_nil,
      powWord_length, Nat.succ_mul]
    have h2 : t.length + 1 + 1 = t.length + 2 := by omega
    rw [h2]
    omega
  rw [hStartEq, hEndEq] at habs
  have hsplitZ : encodeWord (uWord t p q) (vWord t p) (zWord t q) =
      encodeWord (uWord t p q) (vWord t p) [true] ++
      (symBool (uWord t p q) (vWord t p) true ::
       (List.replicate (q - 1) (symB (uWord t p q) (vWord t p)) ++
        encodeWord (uWord t p q) (vWord t p) (false :: t))) := by
    have hrepZ : List.replicate (q + 1) true = [true] ++ ([true] ++ List.replicate (q - 1) true) := by
      rw [replicate_split (a := 1) (b := 1 + (q - 1)) (by omega)]
      rw [replicate_add 1 (q - 1)]
      simp
    unfold zWord
    rw [hrepZ]
    simp only [encodeWord, List.map_append, List.map_cons, List.map_nil,
      List.map_replicate, symBool, ite_true, List.cons_append, List.nil_append]
  have hctxAbs := Steps.context
    (List.replicate (q - 1) (symS t p q 0 (by omega)))
    (symBool (uWord t p q) (vWord t p) true ::
     (List.replicate (q - 1) (symB (uWord t p q) (vWord t p)) ++
      encodeWord (uWord t p q) (vWord t p) (false :: t))) habs
  have hLHS :
      List.replicate q (symS t p q 0 (by omega)) ++
      encodeWord (uWord t p q) (vWord t p) (false :: t) ++
      encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) j) ++
      encodeWord (uWord t p q) (vWord t p) (zWord t q) =
      List.replicate (q - 1) (symS t p q 0 (by omega)) ++
      (symS t p q 0 (by omega) :: encodeWord (uWord t p q) (vWord t p) mid) ++
      (symBool (uWord t p q) (vWord t p) true ::
       (List.replicate (q - 1) (symB (uWord t p q) (vWord t p)) ++
        encodeWord (uWord t p q) (vWord t p) (false :: t))) := by
    rw [hBq, hsplitZ]
    simp [mid, encodeWord, List.map_append, List.append_assoc]
  rw [hLHS]
  -- Substep 4a-2: `S_{j + 1}` mismatches on `b` (true) -> `[S_{j + 1}, B]`
  have hidxLt : (j + 1) * (t.length + 2) + 1 < (vWord t p).length := by
    rw [vWord_length]
    have h1 : (j + 2) * (t.length + 2) ≤ p * (t.length + 2) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (j + 2) * (t.length + 2) = (j + 1) * (t.length + 2) + (t.length + 2) :=
      Nat.succ_mul (j + 1) (t.length + 2)
    omega
  have hV_at_Sj1 : (vWord t p)[(j + 1) * (t.length + 2) + 1]'hidxLt = false := by
    have hsp : vWord t p = ([true] ++ mid) ++ false :: (t ++ powWord (true :: false :: t) (p - 2 - j)) := by
      simpa [suf, List.append_assoc] using hsplitV
    have hlen : ([true] ++ mid).length = (j + 1) * (t.length + 2) + 1 := by
      simp only [mid, List.length_append, List.length_cons, List.length_nil, powWord_length, Nat.succ_mul]
      have h2 : t.length + 1 + 1 = t.length + 2 := by omega
      rw [h2]
      omega
    have hget := getElem_of_eq_append_cons hsp (by rw [hlen]; exact hidxLt)
    simpa only [hlen] using hget
  have hmis := step_prefV_mismatch (uWord t p q) (vWord t p) hu hidxLt true (by simp [hV_at_Sj1])
  rw [hcapB] at hmis
  have hctxMis := Step.context
    (List.replicate (q - 1) (symS t p q 0 (by omega)))
    (List.replicate (q - 1) (symB (uWord t p q) (vWord t p)) ++
     encodeWord (uWord t p q) (vWord t p) (false :: t)) hmis
  -- Substep 4a-3: B absorbs b^(q - 1) -> B^q
  have hrepB := steps_B_replicate (uWord t p q) (vWord t p) hu hv1 hu0 hv1_eq (q - 1)
  have hBeq : prefV (uWord t p q) (vWord t p) 0 (by omega) = symS t p q 0 (by omega) := by
    apply Fin.ext; simp [prefV, symS]
  have hqSub : (q - 1) + 1 = q := by omega
  rw [hBeq, hqSub] at hrepB
  have hctxRep := Steps.context
    (List.replicate (q - 1) (symS t p q 0 (by omega)) ++ [symS t p q (j + 1) hj])
    (encodeWord (uWord t p q) (vWord t p) (false :: t)) hrepB
  -- Combine all 3 substeps
  have hmidEq1 :
      List.replicate (q - 1) (symS t p q 0 (by omega)) ++
      [symS t p q (j + 1) hj] ++
      (symBool (uWord t p q) (vWord t p) true ::
       (List.replicate (q - 1) (symB (uWord t p q) (vWord t p)) ++
        encodeWord (uWord t p q) (vWord t p) (false :: t))) =
      List.replicate (q - 1) (symS t p q 0 (by omega)) ++
      [prefV (uWord t p q) (vWord t p) ((j + 1) * (t.length + 2)) (by omega),
       symBool (uWord t p q) (vWord t p) true] ++
      (List.replicate (q - 1) (symB (uWord t p q) (vWord t p)) ++
       encodeWord (uWord t p q) (vWord t p) (false :: t)) := by
    simp [symS, List.append_assoc]
  have hmidEq2 :
      List.replicate (q - 1) (symS t p q 0 (by omega)) ++
      [prefV (uWord t p q) (vWord t p) ((j + 1) * (t.length + 2)) (by omega),
       symS t p q 0 (by omega)] ++
      (List.replicate (q - 1) (symB (uWord t p q) (vWord t p)) ++
       encodeWord (uWord t p q) (vWord t p) (false :: t)) =
      (List.replicate (q - 1) (symS t p q 0 (by omega)) ++ [symS t p q (j + 1) hj]) ++
      (symS t p q 0 (by omega) :: List.replicate (q - 1) (symB (uWord t p q) (vWord t p))) ++
      encodeWord (uWord t p q) (vWord t p) (false :: t) := by
    simp [symS, List.append_assoc]
  rw [hmidEq1] at hctxAbs
  rw [hmidEq2] at hctxMis
  exact Steps.trans hctxAbs (Steps.trans (Steps.single hctxMis) hctxRep)

/-- Iterated Lemma 4a over any list `L` with `∀ j ∈ L, j ≤ p - 2`. -/
private theorem steps_B_process_list (hp : 2 ≤ p) (hq : 2 ≤ q) (L : List Nat) (hL : ∀ j ∈ L, j ≤ p - 2) :
    Steps (adianSRS (uWord t p q) (vWord t p))
      (List.replicate q (symS t p q 0 (by omega)) ++
       encodeWord (uWord t p q) (vWord t p) (false :: t) ++
       L.flatMap (fun j =>
         encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) j) ++
         encodeWord (uWord t p q) (vWord t p) (zWord t q)))
      (encodeSList t p q hp (stepList q L) ++
       List.replicate q (symS t p q 0 (by omega)) ++
       encodeWord (uWord t p q) (vWord t p) (false :: t)) := by
  induction L with
  | nil =>
      simp [stepList, encodeSList]
      exact Steps.refl _
  | cons j js ih =>
      have hjle : j ≤ p - 2 := hL j (by simp)
      have hj : j + 1 < p := by omega
      have hjs : ∀ k ∈ js, k ≤ p - 2 := fun k hk => hL k (by simp [hk])
      have h1 := Steps.context []
        (js.flatMap (fun k =>
          encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) k) ++
          encodeWord (uWord t p q) (vWord t p) (zWord t q)))
        (steps_B_step_lt t p q hp hq hj)
      have h2 := Steps.context
        (List.replicate (q - 1) (symS t p q 0 (by omega)) ++ [symS t p q (j + 1) hj])
        [] (ih hjs)
      have hEncHead :
          encodeSList t p q hp (stepList q (j :: js)) =
          (List.replicate (q - 1) (symS t p q 0 (by omega)) ++ [symS t p q (j + 1) hj]) ++
          encodeSList t p q hp (stepList q js) := by
        have hrep : encodeSList t p q hp (List.replicate (q - 1) 0) =
            List.replicate (q - 1) (symS t p q 0 (by omega)) := by
          unfold encodeSList
          rw [List.map_replicate]
          simp [show (0 : Nat) < p by omega]
        unfold stepList encodeSList
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, hj, dite_true]
        rw [List.map_replicate]
        simp [show (0 : Nat) < p by omega, List.append_assoc]
      simp only [List.nil_append, List.append_nil, List.flatMap_cons, List.append_assoc] at h1 h2 ⊢
      rw [hEncHead]
      simp only [List.append_assoc] at h2 ⊢
      exact Steps.trans h1 h2

/-- Lemma 4b: `B^q ++ encode(s) ++ encode((b::s)^(p - 1)) ->* B^(q - 1) ++ [V]`. -/
private theorem steps_B_finish (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Steps (adianSRS (uWord t p q) (vWord t p))
      (List.replicate q (symS t p q 0 (by omega)) ++
       encodeWord (uWord t p q) (vWord t p) (false :: t) ++
       encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) (p - 1)))
      (List.replicate (q - 1) (symS t p q 0 (by omega)) ++ [symV t p q hp]) := by
  have hu : 0 < (uWord t p q).length := by rw [uWord_length]; omega
  have hBq : List.replicate q (symS t p q 0 (by omega)) =
      List.replicate (q - 1) (symS t p q 0 (by omega)) ++ [symS t p q 0 (by omega)] := by
    simpa using replicate_split (a := q - 1) (b := 1) (by omega) (symS t p q 0 (by omega))
  have hsplitV : vWord t p = [true] ++ xWord t p ++ [] := by
    simpa using vWord_eq_bx t p hp
  have habs := steps_prefV_absorb (uWord t p q) (vWord t p) hu [true] (xWord t p) [] hsplitV (by simp)
  have hStartEq : prefV (uWord t p q) (vWord t p) ([true].length - 1) (by rw [hsplitV]; simp) =
      symS t p q 0 (by omega) := by
    apply Fin.ext; simp [prefV, symS]
  have hEndEq : prefV (uWord t p q) (vWord t p) ([true].length + (xWord t p).length - 1) (by rw [hsplitV]; simp) =
      symV t p q hp := by
    apply Fin.ext
    simp only [prefV, symV]
    have hlen : [true].length + (xWord t p).length = (vWord t p).length := by
      rw [hsplitV]; simp; omega
    omega
  rw [hStartEq, hEndEq] at habs
  have hctx := Steps.context (List.replicate (q - 1) (symS t p q 0 (by omega))) [] habs
  have hLHS :
      List.replicate q (symS t p q 0 (by omega)) ++
      encodeWord (uWord t p q) (vWord t p) (false :: t) ++
      encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) (p - 1)) =
      List.replicate (q - 1) (symS t p q 0 (by omega)) ++
      (symS t p q 0 (by omega) :: encodeWord (uWord t p q) (vWord t p) (xWord t p)) ++ [] := by
    rw [hBq]
    simp [xWord, encodeWord, List.map_append, List.append_assoc]
  rw [hLHS]
  simpa using hctx

/-- Core macro-cycle theorem:
    for `T = L ++ [p - 1] ++ R` (with `∀ j ∈ L, j ≤ p - 2` and `∀ j ∈ R, j < p`),
    `[P1] ++ encodeS(T) ++ [V] ->+ [Pp] ++ ([P1] ++ encodeS(stepList q L ++ 0^(q-1)) ++ [V]) ++ suf`. -/
private theorem plus_macro_cycle (hp : 2 ≤ p) (hq : 2 ≤ q)
    (L R : List Nat) (hL : ∀ j ∈ L, j ≤ p - 2) (hR : ∀ j ∈ R, j < p) :
    ∃ suf : List (Fin (2 + (uWord t p q).length + (vWord t p).length)),
      Plus (adianSRS (uWord t p q) (vWord t p))
        ([symP1 t p q hp] ++ encodeSList t p q hp (L ++ (p - 1) :: R) ++ [symV t p q hp])
        ([symPp t p q hp] ++
          ([symP1 t p q hp] ++
           encodeSList t p q hp (stepList q L ++ List.replicate (q - 1) 0) ++
           [symV t p q hp]) ++
          suf) := by
  let encX := encodeWord (uWord t p q) (vWord t p) (xWord t p)
  let encZ := encodeWord (uWord t p q) (vWord t p) (zWord t q)
  let encS := encodeWord (uWord t p q) (vWord t p) (false :: t)
  let encBS := fun j => encodeWord (uWord t p q) (vWord t p) (powWord (true :: false :: t) j)
  let gR := R.flatMap (fun j => encZ ++ encBS j)
  let suf := gR ++ encZ
  refine ⟨suf, ?_⟩
  have hT : ∀ j ∈ L ++ (p - 1) :: R, j < p := by
    intro j hj
    rw [List.mem_append, List.mem_cons] at hj
    rcases hj with h1 | rfl | h2
    · have := hL j h1; omega
    · omega
    · exact hR j h2
  -- Step 1: Fire `V -> encX ++ encZ` (this provides the strict `Plus` step!)
  have h1 : Plus (adianSRS (uWord t p q) (vWord t p))
      ([symP1 t p q hp] ++ encodeSList t p q hp (L ++ (p - 1) :: R) ++ [symV t p q hp])
      ([symP1 t p q hp] ++ (encodeSList t p q hp (L ++ (p - 1) :: R) ++ encX) ++ encZ) := by
    have hs := Step.context ([symP1 t p q hp] ++ encodeSList t p q hp (L ++ (p - 1) :: R)) [] (step_V_fire t p q hp)
    simpa [encX, encZ, List.append_assoc] using Plus.single hs
  -- Step 2: Sweep `encX` left through `L ++ (p - 1) :: R`
  have h2 : Steps (adianSRS (uWord t p q) (vWord t p))
      ([symP1 t p q hp] ++ (encodeSList t p q hp (L ++ (p - 1) :: R) ++ encX) ++ encZ)
      (([symP1 t p q hp] ++ encX ++ encZ) ++
        L.flatMap (fun j => encBS j ++ encZ) ++ encBS (p - 1) ++ suf) := by
    have hs := Steps.context [symP1 t p q hp] encZ (steps_sweep_x t p q hp (L ++ (p - 1) :: R) hT)
    have hshift :
        (L ++ (p - 1) :: R).flatMap (fun j => encZ ++ encBS j) ++ encZ =
        encZ ++ L.flatMap (fun j => encBS j ++ encZ) ++ encBS (p - 1) ++ suf := by
      simp only [List.flatMap_append, List.flatMap_cons]
      have hsh := flatMap_shift encZ encBS L
      calc
        L.flatMap (fun j => encZ ++ encBS j) ++ ((encZ ++ encBS (p - 1)) ++ gR) ++ encZ
            = (L.flatMap (fun j => encZ ++ encBS j) ++ encZ) ++ encBS (p - 1) ++ (gR ++ encZ) := by
                simp [List.append_assoc]
        _   = (encZ ++ L.flatMap (fun j => encBS j ++ encZ)) ++ encBS (p - 1) ++ suf := by
                rw [hsh]
        _   = encZ ++ L.flatMap (fun j => encBS j ++ encZ) ++ encBS (p - 1) ++ suf := by
                simp [List.append_assoc]
    have hEqR :
        [symP1 t p q hp] ++ (encX ++ (L ++ (p - 1) :: R).flatMap (fun j => encZ ++ encBS j)) ++ encZ =
        ([symP1 t p q hp] ++ encX ++ encZ) ++ L.flatMap (fun j => encBS j ++ encZ) ++ encBS (p - 1) ++ suf := by
      calc
        [symP1 t p q hp] ++ (encX ++ (L ++ (p - 1) :: R).flatMap (fun j => encZ ++ encBS j)) ++ encZ
            = [symP1 t p q hp] ++ encX ++ ((L ++ (p - 1) :: R).flatMap (fun j => encZ ++ encBS j) ++ encZ) := by
                simp [List.append_assoc]
        _   = [symP1 t p q hp] ++ encX ++ (encZ ++ L.flatMap (fun j => encBS j ++ encZ) ++ encBS (p - 1) ++ suf) := by
                rw [hshift]
        _   = ([symP1 t p q hp] ++ encX ++ encZ) ++ L.flatMap (fun j => encBS j ++ encZ) ++ encBS (p - 1) ++ suf := by
                simp [List.append_assoc]
    rw [← hEqR]
    exact hs
  -- Step 3: Apply `steps_P1_xz` on `[P1] ++ encX ++ encZ`
  have h3 : Steps (adianSRS (uWord t p q) (vWord t p))
      (([symP1 t p q hp] ++ encX ++ encZ) ++
        L.flatMap (fun j => encBS j ++ encZ) ++ encBS (p - 1) ++ suf)
      ([symPp t p q hp, symP1 t p q hp] ++
        (List.replicate q (symS t p q 0 (by omega)) ++ encS ++
         L.flatMap (fun j => encBS j ++ encZ)) ++ encBS (p - 1) ++ suf) := by
    have hs := Steps.context [] (L.flatMap (fun j => encBS j ++ encZ) ++ encBS (p - 1) ++ suf)
      (steps_P1_xz t p q hp hq)
    simpa [encX, encZ, encS, List.append_assoc] using hs
  -- Step 4: Process `L` left-to-right via `steps_B_process_list`
  have h4 : Steps (adianSRS (uWord t p q) (vWord t p))
      ([symPp t p q hp, symP1 t p q hp] ++
        (List.replicate q (symS t p q 0 (by omega)) ++ encS ++
         L.flatMap (fun j => encBS j ++ encZ)) ++ encBS (p - 1) ++ suf)
      (([symPp t p q hp, symP1 t p q hp] ++ encodeSList t p q hp (stepList q L)) ++
        (List.replicate q (symS t p q 0 (by omega)) ++ encS ++ encBS (p - 1)) ++ suf) := by
    have hs := Steps.context [symPp t p q hp, symP1 t p q hp] (encBS (p - 1) ++ suf)
      (steps_B_process_list t p q hp hq L hL)
    simpa [encS, encBS, encZ, List.append_assoc] using hs
  -- Step 5: Finish `(b::s)^(p - 1)` via `steps_B_finish`
  have h5 : Steps (adianSRS (uWord t p q) (vWord t p))
      (([symPp t p q hp, symP1 t p q hp] ++ encodeSList t p q hp (stepList q L)) ++
        (List.replicate q (symS t p q 0 (by omega)) ++ encS ++ encBS (p - 1)) ++ suf)
      ([symPp t p q hp] ++
        ([symP1 t p q hp] ++
         encodeSList t p q hp (stepList q L ++ List.replicate (q - 1) 0) ++
         [symV t p q hp]) ++
        suf) := by
    have hs := Steps.context ([symPp t p q hp, symP1 t p q hp] ++ encodeSList t p q hp (stepList q L)) suf
      (steps_B_finish t p q hp hq)
    have hEncTail :
        encodeSList t p q hp (stepList q L ++ List.replicate (q - 1) 0) =
        encodeSList t p q hp (stepList q L) ++ List.replicate (q - 1) (symS t p q 0 (by omega)) := by
      unfold encodeSList
      rw [List.map_append, List.map_replicate]
      simp [show (0 : Nat) < p by omega]
    rw [hEncTail]
    simpa [encS, encBS, List.append_assoc] using hs
  exact Plus.trans_steps (Plus.trans_steps (Plus.trans_steps (Plus.trans_steps h1 h2) h3) h4) h5

/-- Main General Infinite-Family Theorem:
    For EVERY binary word `s = false :: t` (starting with `a`), EVERY `p ≥ 2`, and EVERY `q ≥ 2`,
    the Adian prefix-parser SRS for `((s ++ [b])^p ++ b^q ++ s, (b :: s)^p)` is non-terminating. -/
theorem adian_general_family_not_terminating (t : List Bool) (p q : Nat)
    (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ¬ Terminating (adianSRS (adianWordU (false :: t) p q) (adianWordV (false :: t) p)) := by
  let Inv : List (Fin (2 + (uWord t p q).length + (vWord t p).length)) → Prop := fun w =>
    ∃ pre suf T,
      w = pre ++ ([symP1 t p q hp] ++ encodeSList t p q hp T ++ [symV t p q hp]) ++ suf ∧
      (∀ j ∈ T, j < p) ∧
      Chain (p - 1) T
  let T0 := List.range p
  have hT0_lt : ∀ j ∈ T0, j < p := by
    intro j hj
    rw [List.mem_range] at hj
    exact hj
  have hT0_chain : Chain (p - 1) T0 := by
    have hEq : (p - 1) + 1 = p := by omega
    simpa [T0, hEq] using chain_range (p - 1)
  refine not_terminating_of_invariant Inv
    ([symP1 t p q hp] ++ encodeSList t p q hp T0 ++ [symV t p q hp])
    ⟨[], [], T0, by simp, hT0_lt, hT0_chain⟩ ?_
  intro w ⟨pre, suf, T, hw, hTlt, hTchain⟩
  have hpSplit : p - 1 = (p - 2) + 1 := by omega
  rw [hpSplit] at hTchain
  cases hTchain with
  | succ L R hLle hLchain =>
      have hRlt : ∀ j ∈ R, j < p := by
        intro j hj
        exact hTlt j (by simp [hj])
      have hLle' : ∀ j ∈ L, j ≤ p - 2 := hLle
      have hEqT : L ++ (p - 2 + 1) :: R = L ++ (p - 1) :: R := by
        rw [← hpSplit]
      rw [hEqT] at hw
      rcases plus_macro_cycle t p q hp hq L R hLle' hRlt with ⟨suf1, hcyc⟩
      let T' := stepList q L ++ List.replicate (q - 1) 0
      refine ⟨pre ++ ([symPp t p q hp] ++ ([symP1 t p q hp] ++ encodeSList t p q hp T' ++ [symV t p q hp]) ++ suf1) ++ suf, ?_, ?_⟩
      · rw [hw]
        exact Plus.context pre suf hcyc
      · refine ⟨pre ++ [symPp t p q hp], suf1 ++ suf, T', by simp [List.append_assoc], ?_, ?_⟩
        · intro j hj
          rw [List.mem_append] at hj
          rcases hj with h1 | h2
          · have := stepList_le hLle' j h1
            omega
          · rw [List.mem_replicate] at h2
            omega
        · rw [hpSplit]
          exact chain_stepList hq (List.replicate (q - 1) 0) hLchain

end GeneralFamily

/-! ## 7. Canonical `(ab)^p b^q a = (ba)^p` Corollary & Alphabet/Swap Symmetries -/

/-- Exact sharp infinite-family theorem for `(ab)^p b^q a = (ba)^p`:
    non-terminating for EVERY `p ≥ 2` and EVERY `q ≥ 2`. -/
theorem adian_abpq_not_terminating (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ¬ Terminating (adianSRS (abpqWordU p q) (abpqWordV p)) :=
  adian_general_family_not_terminating [] p q hp hq

/-- Bit-flip symbol bijection (`0 ↔ 1`, fixing all prefix indices `≥ 2`). -/
def flipSym (u v : List Bool) (x : Fin (2 + u.length + v.length)) :
    Fin (2 + (u.map (! ·)).length + (v.map (! ·)).length) :=
  match x with
  | ⟨0, _⟩ => ⟨1, by simp; omega⟩
  | ⟨1, _⟩ => ⟨0, by simp; omega⟩
  | ⟨n + 2, h⟩ => ⟨n + 2, by simp; exact h⟩

theorem flipSym_symBool (u v : List Bool) (c : Bool) :
    flipSym u v (symBool u v c) = symBool (u.map (! ·)) (v.map (! ·)) (!c) := by
  cases c <;> rfl

theorem flipSym_prefU (u v : List Bool) (i : Nat) (hi : i < u.length) :
    flipSym u v (prefU u v i hi) = prefU (u.map (! ·)) (v.map (! ·)) i (by simp [hi]) := by
  apply Fin.ext
  have hfin : prefU u v i hi = ⟨i + 2, by omega⟩ := by
    apply Fin.ext; simp [prefU]; omega
  rw [hfin]
  simp [flipSym, prefU]
  omega

theorem flipSym_prefV (u v : List Bool) (j : Nat) (hj : j < v.length) :
    flipSym u v (prefV u v j hj) = prefV (u.map (! ·)) (v.map (! ·)) j (by simp [hj]) := by
  apply Fin.ext
  have hfin : prefV u v j hj = ⟨(u.length + j) + 2, by omega⟩ := by
    apply Fin.ext; simp [prefV]; omega
  rw [hfin]
  simp [flipSym, prefV]
  omega

theorem flipSym_capOf (u v : List Bool) (hu : 0 < u.length) (hv : 0 < v.length) (c : Bool) :
    flipSym u v (capOf u v c) = capOf (u.map (! ·)) (v.map (! ·)) (!c) := by
  have hu' : 0 < (u.map (! ·)).length := by simp [hu]
  have hv' : 0 < (v.map (! ·)).length := by simp [hv]
  have hget : (u.map (! ·))[0]'hu' = !(u[0]'hu) := by simp
  have h0 : flipSym u v ⟨2, by omega⟩ = ⟨2, by simp; omega⟩ := by
    simpa [prefU] using flipSym_prefU u v 0 hu
  have h1 : flipSym u v ⟨2 + u.length, by omega⟩ = ⟨2 + (u.map (! ·)).length, by simp; omega⟩ := by
    simpa [prefV] using flipSym_prefV u v 0 hv
  simp only [capOf, hu, hv, hu', hv', and_self, dite_true, hget]
  cases hc : c <;> cases hu0 : u[0]'hu
  · simpa using h0
  · simpa using h1
  · simpa using h1
  · simpa using h0

theorem flipSym_encodeWord (u v w : List Bool) :
    (encodeWord u v w).map (flipSym u v) = encodeWord (u.map (! ·)) (v.map (! ·)) (w.map (! ·)) := by
  induction w with
  | nil => simp [encodeWord]
  | cons c cs _ =>
      simp [encodeWord, flipSym_symBool]

theorem mem_mkPrefixRulesAux_map_flip {u v w : List Bool}
    (pref1 : (i : Nat) → i < w.length → Fin (2 + u.length + v.length))
    (pref2 : (i : Nat) → i < (w.map (! ·)).length → Fin (2 + (u.map (! ·)).length + (v.map (! ·)).length))
    (hpref : ∀ i (hi : i < w.length), flipSym u v (pref1 i hi) = pref2 i (by simp [hi]))
    (hu : 0 < u.length) (hv : 0 < v.length)
    {n : Nat} (hn : n < w.length)
    {r : Rule (2 + u.length + v.length)}
    (hr : r ∈ mkPrefixRulesAux w pref1 (symA u v) (symB u v) (capOf u v false) (capOf u v true) n hn) :
    ({ lhs := r.lhs.map (flipSym u v), rhs := r.rhs.map (flipSym u v) } :
      Rule (2 + (u.map (! ·)).length + (v.map (! ·)).length))
      ∈ mkPrefixRulesAux (w.map (! ·)) pref2
          (symA (u.map (! ·)) (v.map (! ·))) (symB (u.map (! ·)) (v.map (! ·)))
          (capOf (u.map (! ·)) (v.map (! ·)) false) (capOf (u.map (! ·)) (v.map (! ·)) true)
          n (by simp [hn]) := by
  induction n with
  | zero => simp [mkPrefixRulesAux] at hr
  | succ m ih =>
      simp only [mkPrefixRulesAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hprev | hA | hB
      · simp only [mkPrefixRulesAux, List.mem_append]
        exact Or.inl (ih (Nat.lt_of_succ_lt hn) hprev)
      · subst hA
        have hget : (w.map (! ·))[m + 1]'(by simp [hn]) = !(w[m + 1]'hn) := by simp
        have hmem := mem_mkPrefixRulesAux_b (w.map (! ·)) pref2
          (symA (u.map (! ·)) (v.map (! ·))) (symB (u.map (! ·)) (v.map (! ·)))
          (capOf (u.map (! ·)) (v.map (! ·)) false) (capOf (u.map (! ·)) (v.map (! ·)) true)
          (n := m + 1) (by simp [hn]) (i := m) (Nat.lt_succ_self m)
        have hA0 : flipSym u v (symA u v) = symB (u.map (! ·)) (v.map (! ·)) := by
          simpa [symBool] using flipSym_symBool u v false
        have hcA : flipSym u v (capOf u v false) = capOf (u.map (! ·)) (v.map (! ·)) true := by
          simpa using flipSym_capOf u v hu hv false
        cases hch : w[m + 1]'hn <;>
          simpa [hch, hget, hpref, hA0, hcA] using hmem
      · subst hB
        have hget : (w.map (! ·))[m + 1]'(by simp [hn]) = !(w[m + 1]'hn) := by simp
        have hmem := mem_mkPrefixRulesAux_a (w.map (! ·)) pref2
          (symA (u.map (! ·)) (v.map (! ·))) (symB (u.map (! ·)) (v.map (! ·)))
          (capOf (u.map (! ·)) (v.map (! ·)) false) (capOf (u.map (! ·)) (v.map (! ·)) true)
          (n := m + 1) (by simp [hn]) (i := m) (Nat.lt_succ_self m)
        have hB0 : flipSym u v (symB u v) = symA (u.map (! ·)) (v.map (! ·)) := by
          simpa [symBool] using flipSym_symBool u v true
        have hcB : flipSym u v (capOf u v true) = capOf (u.map (! ·)) (v.map (! ·)) false := by
          simpa using flipSym_capOf u v hu hv true
        cases hch : w[m + 1]'hn <;>
          simpa [hch, hget, hpref, hB0, hcB] using hmem

/-- Alphabet bit-flip (`a ↔ b`) symmetry of `adianSRS`. -/
theorem adianSRS_flip_not_terminating (u v : List Bool) (hu : 0 < u.length) (hv : 0 < v.length)
    (hnt : ¬ Terminating (adianSRS u v)) :
    ¬ Terminating (adianSRS (u.map (! ·)) (v.map (! ·))) := by
  refine not_terminating_of_srs_equiv (flipSym u v) ?_ hnt
  intro r hr
  have hu' : 0 < (u.map (! ·)).length := by simp [hu]
  have hv' : 0 < (v.map (! ·)).length := by simp [hv]
  simp only [adianSRS, hu, hv, hu', hv', and_self, dite_true, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr ⊢
  rcases hr with (hup | hur) | (hvp | hvr)
  · left; left
    have hm := mem_mkPrefixRulesAux_map_flip (prefU u v) (prefU (u.map (! ·)) (v.map (! ·)))
      (flipSym_prefU u v) hu hv (by omega) hup
    simpa [List.length_map] using hm
  · left; right
    subst hur
    simp only [List.map_cons, List.map_nil, flipSym_prefU, flipSym_encodeWord]
    congr 1
    · congr 1; apply Fin.ext; simp [prefU]
  · right; left
    have hm := mem_mkPrefixRulesAux_map_flip (prefV u v) (prefV (u.map (! ·)) (v.map (! ·)))
      (flipSym_prefV u v) hu hv (by omega) hvp
    simpa [List.length_map] using hm
  · right; right
    subst hvr
    simp only [List.map_cons, List.map_nil, flipSym_prefV, flipSym_encodeWord]
    congr 1
    · congr 1; apply Fin.ext; simp [prefV]

/-- Word-swap symbol bijection (`prefU ↔ prefV`, fixing `0, 1`). -/
def swapSym (u v : List Bool) (x : Fin (2 + u.length + v.length)) :
    Fin (2 + v.length + u.length) :=
  if h1 : x.val < 2 then ⟨x.val, by omega⟩
  else if h2 : x.val < 2 + u.length then ⟨v.length + x.val, by omega⟩
  else ⟨x.val - u.length, by have := x.isLt; omega⟩

theorem swapSym_symBool (u v : List Bool) (c : Bool) :
    swapSym u v (symBool u v c) = symBool v u c := by
  cases c
  · apply Fin.ext; simp [swapSym, symBool, symA]
  · apply Fin.ext; simp [swapSym, symBool, symB]

theorem swapSym_prefU (u v : List Bool) (i : Nat) (hi : i < u.length) :
    swapSym u v (prefU u v i hi) = prefV v u i hi := by
  have h1 : ¬ (2 + i < 2) := by omega
  have h2 : 2 + i < 2 + u.length := by omega
  apply Fin.ext
  simp [swapSym, prefU, prefV, h1, h2]
  omega

theorem swapSym_prefV (u v : List Bool) (j : Nat) (hj : j < v.length) :
    swapSym u v (prefV u v j hj) = prefU v u j hj := by
  have h1 : ¬ (2 + u.length + j < 2) := by omega
  have h2 : ¬ (2 + u.length + j < 2 + u.length) := by omega
  apply Fin.ext
  simp [swapSym, prefU, prefV, h1, h2]
  omega

theorem swapSym_capOf (u v : List Bool) (hu : 0 < u.length) (hv : 0 < v.length)
    (hne : u[0]'hu ≠ v[0]'hv) (c : Bool) :
    swapSym u v (capOf u v c) = capOf v u c := by
  have h0 : swapSym u v ⟨2, by omega⟩ = ⟨2 + v.length, by omega⟩ := by
    simpa [prefU, prefV] using swapSym_prefU u v 0 hu
  have h1 : swapSym u v ⟨2 + u.length, by omega⟩ = ⟨2, by omega⟩ := by
    simpa [prefU, prefV] using swapSym_prefV u v 0 hv
  simp only [capOf, hu, hv, and_self, dite_true]
  cases hc : c <;> cases hu0 : u[0]'hu <;> cases hv0 : v[0]'hv
  · exact absurd (hu0.trans hv0.symm) hne
  · simpa using h0
  · simpa using h1
  · exact absurd (hu0.trans hv0.symm) hne
  · exact absurd (hu0.trans hv0.symm) hne
  · simpa using h1
  · simpa using h0
  · exact absurd (hu0.trans hv0.symm) hne

theorem swapSym_encodeWord (u v w : List Bool) :
    (encodeWord u v w).map (swapSym u v) = encodeWord v u w := by
  induction w with
  | nil => simp [encodeWord]
  | cons c cs _ =>
      simp [encodeWord, swapSym_symBool]

theorem mem_mkPrefixRulesAux_map_swap {u v w : List Bool}
    (pref1 : (i : Nat) → i < w.length → Fin (2 + u.length + v.length))
    (pref2 : (i : Nat) → i < w.length → Fin (2 + v.length + u.length))
    (hpref : ∀ i (hi : i < w.length), swapSym u v (pref1 i hi) = pref2 i hi)
    (hu : 0 < u.length) (hv : 0 < v.length) (hne : u[0]'hu ≠ v[0]'hv)
    {n : Nat} (hn : n < w.length)
    {r : Rule (2 + u.length + v.length)}
    (hr : r ∈ mkPrefixRulesAux w pref1 (symA u v) (symB u v) (capOf u v false) (capOf u v true) n hn) :
    ({ lhs := r.lhs.map (swapSym u v), rhs := r.rhs.map (swapSym u v) } :
      Rule (2 + v.length + u.length))
      ∈ mkPrefixRulesAux w pref2 (symA v u) (symB v u) (capOf v u false) (capOf v u true) n hn := by
  induction n with
  | zero => simp [mkPrefixRulesAux] at hr
  | succ m ih =>
      simp only [mkPrefixRulesAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hprev | hA | hB
      · simp only [mkPrefixRulesAux, List.mem_append]
        exact Or.inl (ih (Nat.lt_of_succ_lt hn) hprev)
      · subst hA
        have hmem := mem_mkPrefixRulesAux_a w pref2 (symA v u) (symB v u)
          (capOf v u false) (capOf v u true) (n := m + 1) hn (i := m) (Nat.lt_succ_self m)
        have hA0 : swapSym u v (symA u v) = symA v u := by
          simpa [symBool] using swapSym_symBool u v false
        have hcA := swapSym_capOf u v hu hv hne false
        cases hch : w[m + 1]'hn <;>
          simpa [hch, hpref, hA0, hcA] using hmem
      · subst hB
        have hmem := mem_mkPrefixRulesAux_b w pref2 (symA v u) (symB v u)
          (capOf v u false) (capOf v u true) (n := m + 1) hn (i := m) (Nat.lt_succ_self m)
        have hB0 : swapSym u v (symB u v) = symB v u := by
          simpa [symBool] using swapSym_symBool u v true
        have hcB := swapSym_capOf u v hu hv hne true
        cases hch : w[m + 1]'hn <;>
          simpa [hch, hpref, hB0, hcB] using hmem

/-- Word-swap (`u ↔ v`) symmetry of `adianSRS` whenever `u[0] ≠ v[0]`. -/
theorem adianSRS_swap_not_terminating (u v : List Bool) (hu : 0 < u.length) (hv : 0 < v.length)
    (hne : u[0]'hu ≠ v[0]'hv) (hnt : ¬ Terminating (adianSRS u v)) :
    ¬ Terminating (adianSRS v u) := by
  refine not_terminating_of_srs_equiv (swapSym u v) ?_ hnt
  intro r hr
  simp only [adianSRS, hu, hv, and_self, dite_true, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr ⊢
  rcases hr with (hup | hur) | (hvp | hvr)
  · right; left
    exact mem_mkPrefixRulesAux_map_swap (prefU u v) (prefV v u)
      (swapSym_prefU u v) hu hv hne (by omega) hup
  · right; right
    subst hur
    simp [swapSym_prefU, swapSym_encodeWord]
  · left; left
    exact mem_mkPrefixRulesAux_map_swap (prefV u v) (prefU v u)
      (swapSym_prefV u v) hu hv hne (by omega) hvp
  · left; right
    subst hvr
    simp [swapSym_prefV, swapSym_encodeWord]

/-- Bit-flipped general infinite-family corollary (`b`-initial word `s = true :: t`). -/
theorem adian_general_family_flip_not_terminating (t : List Bool) (p q : Nat)
    (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ¬ Terminating (adianSRS
        ((adianWordU (false :: t) p q).map (! ·))
        ((adianWordV (false :: t) p).map (! ·))) := by
  have hu : 0 < (adianWordU (false :: t) p q).length := by
    simp [adianWordU, powWord_length]; omega
  have hv : 0 < (adianWordV (false :: t) p).length := by
    simp [adianWordV, powWord_length]
    have : 2 * 2 ≤ p * (t.length + 2) := Nat.mul_le_mul hp (by omega)
    omega
  exact adianSRS_flip_not_terminating _ _ hu hv (adian_general_family_not_terminating t p q hp hq)

/-- Swapped-order general infinite-family corollary (`(v, u)`). -/
theorem adian_general_family_swap_not_terminating (t : List Bool) (p q : Nat)
    (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ¬ Terminating (adianSRS (adianWordV (false :: t) p) (adianWordU (false :: t) p q)) := by
  have hu : 0 < (adianWordU (false :: t) p q).length := by
    simp [adianWordU, powWord_length]; omega
  have hv : 0 < (adianWordV (false :: t) p).length := by
    simp [adianWordV, powWord_length]
    have : 2 * 2 ≤ p * (t.length + 2) := Nat.mul_le_mul hp (by omega)
    omega
  have hu0 : (adianWordU (false :: t) p q)[0]'hu = false := uWord_get0 t p q hp
  have hv0 : (adianWordV (false :: t) p)[0]'hv = true := by
    have hbx := vWord_eq_bx t p hp
    have hsp : adianWordV (false :: t) p = [] ++ true :: xWord t p := by simpa using hbx
    exact getElem_of_eq_append_cons hsp hv
  have hne : (adianWordU (false :: t) p q)[0]'hu ≠ (adianWordV (false :: t) p)[0]'hv := by
    rw [hu0, hv0]; decide
  exact adianSRS_swap_not_terminating _ _ hu hv hne (adian_general_family_not_terminating t p q hp hq)

end AdianSRS

#print axioms AdianSRS.not_terminating_of_srs_equiv
#print axioms AdianSRS.not_terminating_of_invariant
#print axioms AdianSRS.adian_general_family_not_terminating
#print axioms AdianSRS.adian_abpq_not_terminating
#print axioms AdianSRS.adianSRS_flip_not_terminating
#print axioms AdianSRS.adianSRS_swap_not_terminating
#print axioms AdianSRS.adian_general_family_flip_not_terminating
#print axioms AdianSRS.adian_general_family_swap_not_terminating
