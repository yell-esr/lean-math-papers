/-
The Schur-Horn theorem in logarithmically many rounds of plane rotations.
Formalization of all theorems, lemmas and corollaries of the paper; Lean 4 (v4.37.0-rc2) with Mathlib.
No `sorry`, no extra axioms: see the `#print axioms` lines at the end of the file.

STATUS: checked by the user with Lean 4 and Mathlib (toolchain leanprover/lean4:v4.37.0-rc2), no errors.

Correspondence with the paper:
  Theorem 1.1   log_rounds, log_rounds_const, spike_lower      Theorem 1.2   fixed_order
  Theorem 1.4   (a) schur_horn  (b) constant_diagonal  (c) prescribed_diagonal  (d) spike_matrix_lower
  Corollary 1.5 equal_columns     Theorem 1.6  count_lower, count_upper     Theorem 1.7  hollow_lower, hollow_upper
  Lemma 2.1     split_lemma       Example 2.3  example_two_rounds, example_no_zero_sum
  Lemma 3.1     two_involutions   Lemma 4.1    realize_round, realize, diag_complex
  Lemma 5.1     UProd.blocks, block_trace, block_schur
Not contained: statements quoted from the literature, the step-by-step variant of Lemma 2.1, the remarks on Kronecker powers and NP-hardness, numerics.
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module

namespace ParallelSchurHorn
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. Rounds of T-transforms -/

section Rounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `x'` arises from `x` by one round: `T`-transforms on at most `c` disjoint pairs `{i, τ i}` inside `S`. -/
def RoundOn (S : Finset ι) (c : ℕ) (x x' : ι → ℝ) : Prop :=
  ∃ τ : Equiv.Perm ι, (∀ i, τ (τ i) = i) ∧ (∀ i, i ∉ S → τ i = i) ∧ τ.support.card ≤ 2 * c ∧
    (∀ i, x' i ∈ Set.uIcc (x i) (x (τ i))) ∧ ∀ i, x' i + x' (τ i) = x i + x (τ i)

/-- `z` arises from `x` by `t` rounds inside `S` with at most `m` `T`-transforms in total. -/
inductive ReachOn (S : Finset ι) : ℕ → ℕ → (ι → ℝ) → (ι → ℝ) → Prop
  | refl (x : ι → ℝ) : ReachOn S 0 0 x x
  | step {c t m : ℕ} {x x' z : ι → ℝ} :
      RoundOn S c x x' → ReachOn S t m x' z → ReachOn S (t + 1) (c + m) x z

theorem round_idle (S : Finset ι) (c : ℕ) (x : ι → ℝ) : RoundOn S c x x :=
  ⟨1, by simp, by simp, by simp, by simp, by simp⟩

theorem RoundOn.mono {S T : Finset ι} {c d : ℕ} {x x' : ι → ℝ} (h : RoundOn S c x x')
    (hS : S ⊆ T) (hc : c ≤ d) : RoundOn T d x x' := by
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨τ, h1, fun i hi => h2 i (fun h => hi (hS h)), by omega, h4, h5⟩

theorem reach_idle (S : Finset ι) (t m : ℕ) (x : ι → ℝ) (h : m = 0 ∨ 0 < t) : ReachOn S t m x x := by
  induction t generalizing m with
  | zero =>
    rcases h with h | h
    · subst h; exact .refl x
    · omega
  | succ t ih => simpa using ReachOn.step (round_idle S m x) (ih 0 (Or.inl rfl))

theorem ReachOn.pad {S : Finset ι} {t m : ℕ} {x z : ι → ℝ} (h : ReachOn S t m x z) :
    ∀ {t' : ℕ}, t ≤ t' → ReachOn S t' m x z := by
  induction h with
  | refl x => intro t' _; exact reach_idle S t' 0 x (Or.inl rfl)
  | @step c t m x x' z h1 _ ih =>
    intro t' ht
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    exact .step h1 (ih (by omega))

theorem ReachOn.monoCount {S : Finset ι} {t m : ℕ} {x z : ι → ℝ} (h : ReachOn S t m x z) :
    ∀ {m' : ℕ}, m ≤ m' → (m' = 0 ∨ 0 < t) → ReachOn S t m' x z := by
  cases h with
  | refl x => intro m' _ h; exact reach_idle S 0 m' x h
  | @step c t m _ x' _ h1 h2 =>
    intro m' hm _
    obtain ⟨d, rfl⟩ : ∃ d, m' = (c + d) + m := ⟨m' - c - m, by omega⟩
    exact .step (h1.mono (Finset.Subset.refl _) (by omega)) h2

theorem ReachOn.monoSet {S T : Finset ι} {t m : ℕ} {x z : ι → ℝ} (h : ReachOn S t m x z)
    (hS : S ⊆ T) : ReachOn T t m x z := by
  induction h with
  | refl x => exact .refl x
  | step h1 _ ih => exact .step (h1.mono hS le_rfl) ih

theorem inv_mem {S : Finset ι} {τ : Equiv.Perm ι} (h1 : ∀ i, τ (τ i) = i)
    (h2 : ∀ i, i ∉ S → τ i = i) {i : ι} (hi : i ∈ S) : τ i ∈ S := by
  by_contra h
  have := h2 _ h
  rw [h1] at this
  exact h (this ▸ hi)

/-- Two rounds in disjoint sets can be done at the same time. -/
theorem round_par {S T : Finset ι} (hST : Disjoint S T) {c d : ℕ} {X X' Y Y' Z : ι → ℝ}
    (h : RoundOn S c X X') (k : RoundOn T d Y Y') (hX : ∀ i ∈ S, Z i = X i) (hY : ∀ i ∈ T, Z i = Y i) :
    RoundOn (S ∪ T) (c + d) Z (fun i => if i ∈ S then X' i else if i ∈ T then Y' i else Z i) := by
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ρ, k1, k2, k3, k4, k5⟩ := k
  have dis : ∀ {i}, i ∈ T → i ∉ S := fun hi hs => (Finset.disjoint_left.mp hST) hs hi
  have eS : ∀ i ∈ S, (τ * ρ) i = τ i := fun i hi => by
    rw [Equiv.Perm.mul_apply, k2 i (fun h => dis h hi)]
  have eT : ∀ i ∈ T, (τ * ρ) i = ρ i := fun i hi => by
    rw [Equiv.Perm.mul_apply, h2 _ (dis (inv_mem k1 k2 hi))]
  have eN : ∀ i, i ∉ S → i ∉ T → (τ * ρ) i = i := fun i h h' => by
    rw [Equiv.Perm.mul_apply, k2 i h', h2 i h]
  have cases : ∀ i, i ∈ S ∨ i ∈ T ∨ (i ∉ S ∧ i ∉ T) := fun i => by tauto
  refine ⟨τ * ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases cases i with hi | hi | ⟨hi, hi'⟩
    · rw [eS i hi, eS _ (inv_mem h1 h2 hi), h1]
    · rw [eT i hi, eT _ (inv_mem k1 k2 hi), k1]
    · rw [eN i hi hi', eN i hi hi']
  · intro i hi
    rw [Finset.mem_union, not_or] at hi
    exact eN i hi.1 hi.2
  · calc (τ * ρ).support.card ≤ (τ.support ∪ ρ.support).card :=
          Finset.card_le_card (Equiv.Perm.support_mul_le τ ρ)
      _ ≤ τ.support.card + ρ.support.card := Finset.card_union_le _ _
      _ ≤ 2 * (c + d) := by omega
  · intro i
    rcases cases i with hi | hi | ⟨hi, hi'⟩
    · have := h4 i
      simp only [eS i hi, hi, ite_true]
      rwa [hX i hi, hX _ (inv_mem h1 h2 hi)]
    · have := k4 i
      simp only [eT i hi, hi, dis hi, ite_true, ite_false]
      rwa [hY i hi, hY _ (inv_mem k1 k2 hi)]
    · simp [eN i hi hi', hi, hi']
  · intro i
    rcases cases i with hi | hi | ⟨hi, hi'⟩
    · have := h5 i
      have hm := inv_mem h1 h2 hi
      simp only [eS i hi, hi, hm, ite_true]
      rwa [hX i hi, hX _ hm]
    · have := k5 i
      have hm := inv_mem k1 k2 hi
      simp only [eT i hi, hi, dis hi, hm, dis hm, ite_true, ite_false]
      rwa [hY i hi, hY _ hm]
    · simp [eN i hi hi', hi, hi']

theorem reach_par {S T : Finset ι} (hST : Disjoint S T) {t m : ℕ} {X X' : ι → ℝ}
    (h : ReachOn S t m X X') : ∀ {m' : ℕ} {Y Y' : ι → ℝ}, ReachOn T t m' Y Y' →
    ∀ {Z : ι → ℝ}, (∀ i ∈ S, Z i = X i) → (∀ i ∈ T, Z i = Y i) →
    ReachOn (S ∪ T) t (m + m') Z (fun i => if i ∈ S then X' i else if i ∈ T then Y' i else Z i) := by
  have dis : ∀ {i}, i ∈ T → i ∉ S := fun hi hs => (Finset.disjoint_left.mp hST) hs hi
  induction h with
  | refl X =>
    intro m' Y Y' k Z hX hY
    cases k
    have : (fun i => if i ∈ S then X i else if i ∈ T then Y i else Z i) = Z := by
      funext i
      split_ifs with h1 h2
      · exact (hX i h1).symm
      · exact (hY i h2).symm
      · rfl
    rw [this]; exact .refl Z
  | @step c t m X X1 X' h1 _ ih =>
    intro m' Y Y' k Z hX hY
    cases k with
    | @step d _ m2 _ Y1 _ k1 k2 =>
      have r := round_par hST h1 k1 hX hY
      have := ih k2 (Z := fun i => if i ∈ S then X1 i else if i ∈ T then Y1 i else Z i)
        (fun i hi => by simp [hi]) (fun i hi => by simp [hi, dis hi])
      have e : (fun i => if i ∈ S then X' i else if i ∈ T then Y' i else
          (if i ∈ S then X1 i else if i ∈ T then Y1 i else Z i))
          = (fun i => if i ∈ S then X' i else if i ∈ T then Y' i else Z i) := by
        funext i; split_ifs <;> rfl
      rw [e] at this
      have := ReachOn.step r this
      convert this using 1
      omega

/-- Relabelling the positions inside `S`. -/
theorem RoundOn.conj {S : Finset ι} {c : ℕ} {x x' : ι → ℝ} (h : RoundOn S c x x')
    (ρ : Equiv.Perm ι) (hρ : ∀ i, i ∉ S → ρ i = i) : RoundOn S c (x ∘ ρ) (x' ∘ ρ) := by
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := h
  have hρ' : ∀ i, i ∉ S → ρ⁻¹ i = i := fun i hi => by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact (hρ i hi).symm
  have e : ∀ i, ρ ((ρ⁻¹ * τ * ρ) i) = τ (ρ i) := fun i => by simp [Equiv.Perm.mul_apply]
  refine ⟨ρ⁻¹ * τ * ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [Equiv.Perm.mul_apply, h1]
  · intro i hi
    simp only [Equiv.Perm.mul_apply]
    rw [hρ i hi, h2 i hi, hρ' i hi]
  · have := Equiv.Perm.card_support_conj (σ := ρ⁻¹) (τ := τ)
    rw [inv_inv] at this
    rw [this]; exact h3
  · intro i
    simp only [Function.comp, e]; exact h4 (ρ i)
  · intro i
    simp only [Function.comp, e]; exact h5 (ρ i)

theorem ReachOn.conj {S : Finset ι} {t m : ℕ} {x z : ι → ℝ} (h : ReachOn S t m x z)
    (ρ : Equiv.Perm ι) (hρ : ∀ i, i ∉ S → ρ i = i) : ReachOn S t m (x ∘ ρ) (z ∘ ρ) := by
  induction h with
  | refl x => exact .refl _
  | step h1 _ ih => exact .step (h1.conj ρ hρ) ih

/-- A transfer of the amount `δ` from position `a` to position `b`. -/
def tr (a b : ι) (δ : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => x i - (if i = a then δ else 0) + (if i = b then δ else 0)

theorem round_tr {S : Finset ι} {a b : ι} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) {δ : ℝ} {x : ι → ℝ}
    (h : δ = 0 ∨ (0 ≤ δ ∧ δ ≤ x a - x b)) : RoundOn S 1 x (tr a b δ x) := by
  rcases h with h | ⟨h0, h1⟩
  · have : tr a b δ x = x := by funext i; simp [tr, h]
    rw [this]; exact round_idle S 1 x
  · refine ⟨Equiv.swap a b, fun i => by simp, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ ha)) (fun h => hi (h ▸ hb))
    · rw [Equiv.Perm.card_support_swap hab]
    · intro i
      rw [Set.mem_uIcc]
      by_cases hia : i = a
      · subst hia; right; simp [tr, hab]; constructor <;> linarith
      · by_cases hib : i = b
        · subst hib; left; simp [tr, hia]; constructor <;> linarith
        · simp [tr, hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]
    · intro i
      by_cases hia : i = a
      · subst hia; simp [tr, hab, hab.symm]
      · by_cases hib : i = b
        · subst hib; simp [tr, hia, hab]
        · simp [tr, hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]

end Rounds

/-! ## 2. The splitting lemma -/

section Split
variable {n : ℕ}

/-- Sum of the first `r` entries. -/
def ps (f : Fin n → ℝ) (r : ℕ) : ℝ := ∑ i, if i.val < r then f i else 0

/-- Partial sums of `f` dominate those of `y`, with equality at the end. -/
def Dom (f y : Fin n → ℝ) : Prop := (∀ r, ps y r ≤ ps f r) ∧ ps y n = ps f n

theorem ps_zero (f : Fin n → ℝ) : ps f 0 = 0 := by simp [ps]

theorem ps_succ (f : Fin n → ℝ) (r : ℕ) (h : r < n) : ps f (r + 1) = ps f r + f ⟨r, h⟩ := by
  have : ∀ i : Fin n, (if i.val < r + 1 then f i else 0)
      = (if i.val < r then f i else 0) + (if i = ⟨r, h⟩ then f i else 0) := by
    intro i
    by_cases h1 : i.val < r
    · have : i ≠ ⟨r, h⟩ := fun e => by rw [e] at h1; simp at h1
      simp [h1, this, Nat.lt_succ_of_lt h1]
    · by_cases h2 : i = ⟨r, h⟩
      · subst h2; simp
      · have : ¬ i.val < r + 1 := fun h3 => h2 (Fin.ext (by simp; omega))
        simp [h1, h2, this]
  unfold ps
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
  simp

theorem ps_ge (f : Fin n → ℝ) {r : ℕ} (h : n ≤ r) : ps f r = ps f n := by
  unfold ps
  refine Finset.sum_congr rfl fun i _ => ?_
  have := i.isLt
  rw [ite_eq_left (by omega), ite_eq_left this]

theorem ps_tr (a b : Fin n) (δ : ℝ) (f : Fin n → ℝ) (r : ℕ) :
    ps (tr a b δ f) r = ps f r - (if a.val < r then δ else 0) + (if b.val < r then δ else 0) := by
  have : ∀ i : Fin n, (if i.val < r then tr a b δ f i else 0)
      = (if i.val < r then f i else 0) - (if i = a then (if a.val < r then δ else 0) else 0)
        + (if i = b then (if b.val < r then δ else 0) else 0) := by
    intro i
    unfold tr
    by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : i.val < r
    all_goals first | subst h1 | skip
    all_goals first | subst h2 | skip
    all_goals (try simp_all)
    all_goals (split_ifs <;> simp_all <;> omega)
  simp only [ps, this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp

theorem comp_swap_eq_tr (f : Fin n → ℝ) (a b : Fin n) (hab : a ≠ b) :
    f ∘ (Equiv.swap a b) = tr a b (f a - f b) f := by
  funext i
  by_cases h1 : i = a
  · subst h1; simp [tr, hab]
  · by_cases h2 : i = b
    · subst h2; simp [tr, h1]
    · simp [tr, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **Splitting lemma.** If the partial sums of `f` dominate those of the decreasing sequence `y`, and
`0 < k < n`, then after a rearrangement of `f` one transfer from a position `< k` to a position `≥ k`
gives a vector that still dominates `y` and has the same sum over the first `k` positions. -/
theorem split_lemma (f y : Fin n → ℝ) (hy : Antitone y) (hD : Dom f y) (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    ∃ (σ : Equiv.Perm (Fin n)) (a b : Fin n) (δ : ℝ), a.val < k ∧ k ≤ b.val ∧
      (δ = 0 ∨ (0 ≤ δ ∧ δ ≤ f (σ a) - f (σ b))) ∧
      Dom (tr a b δ (f ∘ σ)) y ∧ ps (tr a b δ (f ∘ σ)) k = ps y k := by
  have dec : DecidablePred (fun σ : Equiv.Perm (Fin n) => ∀ r ∈ range (n+1), ps y r ≤ ps (f ∘ σ) r) :=
    Classical.decPred _
  let C : Finset (Equiv.Perm (Fin n)) := univ.filter (fun σ => ∀ r ∈ range (n+1), ps y r ≤ ps (f ∘ σ) r)
  have hC : C.Nonempty := ⟨1, by simp [C]; intro r _; exact hD.1 r⟩
  obtain ⟨σ, hσC, hmin⟩ := C.exists_min_image (fun σ => ps (f ∘ σ) k) hC
  have hσ : ∀ r, ps y r ≤ ps (f ∘ σ) r := by
    have h := (Finset.mem_filter.mp hσC).2
    intro r
    by_cases hr : r ≤ n
    · exact h r (by simp; omega)
    · rw [ps_ge y (by omega), ps_ge (f ∘ σ) (r := r) (by omega)]
      exact h n (by simp)
  have total : ∀ ρ : Equiv.Perm (Fin n), ps (f ∘ ρ) n = ps f n := by
    intro ρ
    have e : ∀ g : Fin n → ℝ, ps g n = ∑ i, g i := fun g => by
      unfold ps; exact Finset.sum_congr rfl fun i _ => by simp
    rw [e, e]; exact Equiv.sum_comp ρ f
  set g := f ∘ σ with hg
  set P : ℕ → ℝ := fun r => ps g r - ps y r with hP
  have P0 : ∀ r, 0 ≤ P r := fun r => by simp only [hP]; linarith [hσ r]
  have Pn : P n = 0 := by simp only [hP]; rw [total σ, hD.2]; ring
  have Pz : P 0 = 0 := by simp [hP, ps_zero]
  have Ps : ∀ r (h : r < n), P (r+1) = P r + (g ⟨r, h⟩ - y ⟨r, h⟩) := fun r h => by
    simp only [hP]; rw [ps_succ g r h, ps_succ y r h]; ring
  rcases (P0 k).eq_or_lt with h0 | hpos
  · refine ⟨σ, ⟨0, by omega⟩, ⟨k, hkn⟩, 0, hk, le_rfl, Or.inl rfl, ?_, ?_⟩
    · have : tr (⟨0, by omega⟩ : Fin n) ⟨k, hkn⟩ 0 g = g := by funext i; simp [tr]
      rw [this]
      exact ⟨hσ, by rw [total σ, hD.2]⟩
    · have : tr (⟨0, by omega⟩ : Fin n) ⟨k, hkn⟩ 0 g = g := by funext i; simp [tr]
      rw [this]; simp only [hP] at h0; linarith
  · -- the interval on which the slack is at least `P k`
    obtain ⟨a, haA, hamax⟩ := (((range (k+1)).filter (fun r => P r < P k))).exists_max_image id
      ⟨0, by simp [Pz, hpos]⟩
    obtain ⟨b, hbB, hbmin⟩ := (((Finset.Icc k n).filter (fun r => P r < P k))).exists_min_image id
      ⟨n, by simp [Pn, hpos]; omega⟩
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, id] at haA hamax hbB hbmin
    have hak : a < k := by
      rcases Nat.lt_or_ge a k with h | h
      · exact h
      · have : a = k := by omega
        rw [this] at haA; exact absurd haA.2 (lt_irrefl _)
    have hbk : k < b := by
      rcases Nat.lt_or_ge k b with h | h
      · exact h
      · have : b = k := by omega
        rw [this] at hbB; exact absurd hbB.2 (lt_irrefl _)
    have hA : ∀ r, a < r → r ≤ k → P k ≤ P r := fun r h1 h2 => by
      by_contra h; push Not at h
      have := hamax r ⟨by omega, h⟩; omega
    have hB : ∀ r, k ≤ r → r < b → P k ≤ P r := fun r h1 h2 => by
      by_contra h; push Not at h
      have := hbmin r ⟨⟨h1, by omega⟩, h⟩; omega
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have han : a < n := by omega
    have hbn : b' < n := by omega
    have ga : y ⟨a, han⟩ < g ⟨a, han⟩ := by
      have := Ps a han; have := hA (a+1) (by omega) (by omega); linarith [haA.2]
    have gb : g ⟨b', hbn⟩ < y ⟨b', hbn⟩ := by
      have := Ps b' hbn; have := hB b' (by omega) (by omega); linarith [hbB.2]
    have yab : y ⟨b', hbn⟩ ≤ y ⟨a, han⟩ := hy (by rw [Fin.mk_le_mk]; omega)
    have hne : (⟨a, han⟩ : Fin n) ≠ ⟨b', hbn⟩ := by simp; omega
    -- a transfer of at most `P k` keeps the domination
    have keep : ∀ δ, 0 ≤ δ → δ ≤ P k → ∀ r, ps y r ≤ ps (tr ⟨a, han⟩ ⟨b', hbn⟩ δ g) r := by
      intro δ h1 h2 r
      rw [ps_tr]
      have h3 := P0 r
      simp only [hP] at h3
      by_cases c1 : a < r
      · by_cases c2 : b' < r
        · simp [c1, c2]; linarith
        · have : P k ≤ P r := by
            rcases Nat.lt_or_ge k r with h | h
            · exact hB r h.le (by omega)
            · exact hA r c1 h
          simp only [hP] at this h2
          simp [c1, c2]; linarith
      · have c2 : ¬ b' < r := by omega
        simp [c1, c2]; linarith
    have e1 : a < k := hak
    have e2 : ¬ b' < k := by omega
    by_cases hc : P k ≤ g ⟨a, han⟩ - g ⟨b', hbn⟩
    · refine ⟨σ, ⟨a, han⟩, ⟨b', hbn⟩, P k, hak, by simp; omega, Or.inr ⟨P0 k, hc⟩, ⟨keep _ (P0 k) le_rfl, ?_⟩, ?_⟩
      · rw [ps_tr, total σ, hD.2]; simp [han, hbn]
      · rw [ps_tr]; simp [e1, e2, hP, hg]
    · exfalso
      push Not at hc
      have hs := comp_swap_eq_tr g ⟨a, han⟩ ⟨b', hbn⟩ hne
      have hmem : σ * Equiv.swap ⟨a, han⟩ ⟨b', hbn⟩ ∈ C := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r _ => ?_⟩
        have : f ∘ ⇑(σ * Equiv.swap (⟨a, han⟩ : Fin n) ⟨b', hbn⟩) = g ∘ (Equiv.swap ⟨a, han⟩ ⟨b', hbn⟩) := rfl
        rw [this, hs]
        exact keep _ (by linarith) hc.le r
      have h := hmin _ hmem
      have e : f ∘ ⇑(σ * Equiv.swap (⟨a, han⟩ : Fin n) ⟨b', hbn⟩) = g ∘ (Equiv.swap ⟨a, han⟩ ⟨b', hbn⟩) := rfl
      simp only [e] at h
      rw [hs, ps_tr] at h
      simp [e1, e2] at h
      linarith

end Split

/-! ## 3. Logarithmic number of rounds -/

section Main
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ps_castAdd {k l : ℕ} (f : Fin (k + l) → ℝ) {r : ℕ} (h : r ≤ k) :
    ps f r = ps (fun j => f (Fin.castAdd l j)) r := by
  unfold ps
  rw [Fin.sum_univ_add]
  have : ∑ i : Fin l, (if (Fin.natAdd k i).val < r then f (Fin.natAdd k i) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right]; simp; omega
  rw [this, add_zero]; rfl

theorem ps_natAdd {k l : ℕ} (f : Fin (k + l) → ℝ) (r : ℕ) :
    ps f (k + r) = ps f k + ps (fun j => f (Fin.natAdd k j)) r := by
  rw [ps_castAdd f le_rfl]
  unfold ps
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := i.isLt
    rw [ite_eq_left (by simp; omega), ite_eq_left this]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val < r <;> simp [h]

theorem clog_step {n : ℕ} (hn : 2 ≤ n) : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
  rw [Nat.clog_of_two_le (by norm_num) hn]; congr 2

/-- The positions listed by `e`. -/
def rg {n : ℕ} (e : Fin n ↪ ι) : Finset ι := univ.map e

theorem mem_rg {n : ℕ} (e : Fin n ↪ ι) (i : ι) : i ∈ rg e ↔ ∃ j, e j = i := by simp [rg]

/-- What the recursion delivers. -/
def Good (n t m : ℕ) (e : Fin n ↪ ι) (f : ι → ℝ) (y : Fin n → ℝ) : Prop :=
  ∃ (σ : Equiv.Perm ι) (g : ι → ℝ), (∀ i, i ∉ rg e → σ i = i) ∧ (∀ j, g (e j) = y j) ∧
    (∀ i, i ∉ rg e → g i = f i) ∧ ReachOn (rg e) t m (f ∘ σ) g

/-- The recursion with its first round made explicit: it consists of one transfer. -/
def Good1 (n t m : ℕ) (e : Fin n ↪ ι) (f : ι → ℝ) (y : Fin n → ℝ) : Prop :=
  ∃ (σ : Equiv.Perm ι) (g : ι → ℝ) (p q : ι) (δ : ℝ), (∀ i, i ∉ rg e → σ i = i) ∧
    (∀ j, g (e j) = y j) ∧ (∀ i, i ∉ rg e → g i = f i) ∧ p ∈ rg e ∧ q ∈ rg e ∧ p ≠ q ∧
    (δ = 0 ∨ (0 ≤ δ ∧ δ ≤ f (σ p) - f (σ q))) ∧ ReachOn (rg e) t m (tr p q δ (f ∘ σ)) g

theorem good_step {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ m < n, 1 ≤ m → ∀ (e : Fin m ↪ ι) (f : ι → ℝ) (y : Fin m → ℝ), Antitone y → Dom (f ∘ e) y →
      Good m (Nat.clog 2 m) (m - 1) e f y)
    (e : Fin n ↪ ι) (f : ι → ℝ) (y : Fin n → ℝ) (hy : Antitone y) (hD : Dom (f ∘ e) y) :
    Good1 n (Nat.clog 2 ((n + 1) / 2)) (n - 2) e f y := by
  obtain ⟨k, l, hk, hl, hkl, hhalf, hle⟩ :
      ∃ k l, 0 < k ∧ 0 < l ∧ n = k + l ∧ k = (n + 1) / 2 ∧ l ≤ k :=
    ⟨(n + 1) / 2, n - (n + 1) / 2, by omega, by omega, by omega, rfl, by omega⟩
  subst hkl
  obtain ⟨π, a, b, δ, hak, hkb, hδ, hD', hsum⟩ := split_lemma (f ∘ e) y hy hD k hk (by omega)
  -- lift the rearrangement to `ι`
  let σ0 : Equiv.Perm ι := π.viaFintypeEmbedding e
  have hσ0 : ∀ j, σ0 (e j) = e (π j) := fun j => Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
  have hσ0' : ∀ i, i ∉ rg e → σ0 i = i := fun i hi =>
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by
      rintro ⟨j, rfl⟩; exact hi ((mem_rg e _).2 ⟨j, rfl⟩))
  set F : ι → ℝ := tr (e a) (e b) δ (f ∘ σ0) with hF
  have hFe : ∀ j, F (e j) = tr a b δ ((f ∘ e) ∘ π) j := fun j => by
    simp [hF, tr, hσ0]
  let e1 : Fin k ↪ ι := (Fin.castAddEmb l).trans e
  let e2 : Fin l ↪ ι := (Fin.natAddEmb k).trans e
  have he1 : ∀ j, e1 j = e (Fin.castAdd l j) := fun j => rfl
  have he2 : ∀ j, e2 j = e (Fin.natAdd k j) := fun j => rfl
  have sub1 : rg e1 ⊆ rg e := fun i hi => by
    obtain ⟨j, rfl⟩ := (mem_rg _ _).1 hi; exact (mem_rg _ _).2 ⟨_, rfl⟩
  have sub2 : rg e2 ⊆ rg e := fun i hi => by
    obtain ⟨j, rfl⟩ := (mem_rg _ _).1 hi; exact (mem_rg _ _).2 ⟨_, rfl⟩
  have hdis : Disjoint (rg e1) (rg e2) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨j, rfl⟩ := (mem_rg _ _).1 h1
    obtain ⟨j', h⟩ := (mem_rg _ _).1 h2
    have h := e.injective h
    have h := congrArg Fin.val h
    simp at h; have := j.isLt; omega
  have hun : rg e1 ∪ rg e2 = rg e := by
    apply Finset.Subset.antisymm (Finset.union_subset sub1 sub2)
    intro i hi
    obtain ⟨j, rfl⟩ := (mem_rg _ _).1 hi
    rw [Finset.mem_union]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact Or.inl ((mem_rg _ _).2 ⟨j, rfl⟩)
    · exact Or.inr ((mem_rg _ _).2 ⟨j, rfl⟩)
  set u := tr a b δ ((f ∘ e) ∘ π) with hu
  have D1 : Dom (F ∘ e1) (fun j => y (Fin.castAdd l j)) := by
    have eF : (F ∘ e1) = fun j => u (Fin.castAdd l j) := by funext j; exact hFe _
    have eq : ps (fun j => y (Fin.castAdd l j)) k = ps (fun j => u (Fin.castAdd l j)) k := by
      rw [← ps_castAdd y le_rfl, ← ps_castAdd u le_rfl, hsum]
    rw [eF]
    refine ⟨fun r => ?_, eq⟩
    rcases Nat.le_total r k with h | h
    · rw [← ps_castAdd y h, ← ps_castAdd u h]; exact hD'.1 r
    · rw [ps_ge _ h, ps_ge _ h]; exact eq.le
  have D2 : Dom (F ∘ e2) (fun j => y (Fin.natAdd k j)) := by
    have eF : (F ∘ e2) = fun j => u (Fin.natAdd k j) := by funext j; exact hFe _
    rw [eF]
    refine ⟨fun r => ?_, ?_⟩
    · have := hD'.1 (k + r); rw [ps_natAdd, ps_natAdd, hsum] at this; linarith
    · have := hD'.2; rw [ps_natAdd, ps_natAdd, hsum] at this; linarith
  have hy1 : Antitone (fun j => y (Fin.castAdd l j)) := fun i j h => hy (by
    rw [Fin.le_def] at h ⊢; simpa using h)
  have hy2 : Antitone (fun j => y (Fin.natAdd k j)) := fun i j h => hy (by
    rw [Fin.le_def] at h ⊢; simpa using h)
  obtain ⟨σ1, g1, s1, v1, o1, r1⟩ := ih k (by omega) hk e1 F _ hy1 D1
  obtain ⟨σ2, g2, s2, v2, o2, r2⟩ := ih l (by omega) hl e2 F _ hy2 D2
  have stay : ∀ {S : Finset ι} {σ : Equiv.Perm ι}, (∀ i, i ∉ S → σ i = i) → ∀ i ∈ S, σ i ∈ S := by
    intro S σ h i hi
    by_contra hn
    have := σ.injective (h _ hn)
    rw [this] at hn; exact hn hi
  have ρ1 : ∀ i ∈ rg e1, (σ1 * σ2) i = σ1 i := fun i hi => by
    rw [Equiv.Perm.mul_apply, s2 i (Finset.disjoint_left.mp hdis hi)]
  have ρ2 : ∀ i ∈ rg e2, (σ1 * σ2) i = σ2 i := fun i hi => by
    rw [Equiv.Perm.mul_apply, s1 _ (Finset.disjoint_right.mp hdis (stay s2 i hi))]
  have ρ0 : ∀ i, i ∉ rg e → (σ1 * σ2) i = i := fun i hi => by
    rw [Equiv.Perm.mul_apply, s2 i (fun h => hi (sub2 h)), s1 i (fun h => hi (sub1 h))]
  have hcl : Nat.clog 2 l ≤ Nat.clog 2 k := Nat.clog_mono_right 2 hle
  have R := reach_par hdis r1 (r2.pad hcl) (Z := F ∘ (σ1 * σ2))
    (fun i hi => by simp only [Function.comp, ρ1 i hi]) (fun i hi => by simp only [Function.comp, ρ2 i hi])
  rw [hun] at R
  have hz : ∀ i, i ∉ rg e → F i = f i := fun i hi => by
    have h1 : i ≠ e a := fun h => hi ((mem_rg _ _).2 ⟨a, h.symm⟩)
    have h2 : i ≠ e b := fun h => hi ((mem_rg _ _).2 ⟨b, h.symm⟩)
    simp [hF, tr, h1, h2, hσ0' i hi]
  have hab : a ≠ b := fun h => by rw [h] at hak; omega
  have back : ∀ i ∈ rg e, (σ1 * σ2)⁻¹ i ∈ rg e := by
    refine stay fun i hi => ?_
    rw [Equiv.Perm.inv_eq_iff_eq]; exact (ρ0 i hi).symm
  have hTr : tr ((σ1 * σ2)⁻¹ (e a)) ((σ1 * σ2)⁻¹ (e b)) δ (f ∘ (σ0 * (σ1 * σ2))) = F ∘ (σ1 * σ2) := by
    funext i
    have q : ∀ c : ι, (i = (σ1 * σ2)⁻¹ c) ↔ ((σ1 * σ2) i = c) := fun c => by
      rw [Equiv.Perm.eq_inv_iff_eq]
    simp only [tr, hF, Function.comp, q]
    rfl
  refine ⟨σ0 * (σ1 * σ2), fun i => if i ∈ rg e1 then g1 i else if i ∈ rg e2 then g2 i else (F ∘ ⇑(σ1 * σ2)) i, (σ1 * σ2)⁻¹ (e a), (σ1 * σ2)⁻¹ (e b), δ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 7
  · rw [hTr]
    have ek : Nat.clog 2 ((k + l + 1) / 2) = Nat.clog 2 k := by rw [← hhalf]
    have em : k + l - 2 = (k - 1) + (l - 1) := by omega
    rw [ek, em]
    exact R
  · intro i hi
    rw [Equiv.Perm.mul_apply, ρ0 i hi, hσ0' i hi]
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have : e (Fin.castAdd l j) ∈ rg e1 := (mem_rg _ _).2 ⟨j, rfl⟩
      simp only [this, ite_true]; exact v1 j
    · have h2 : e (Fin.natAdd k j) ∈ rg e2 := (mem_rg _ _).2 ⟨j, rfl⟩
      have h1 := Finset.disjoint_right.mp hdis h2
      simp only [h1, h2, ite_true, ite_false]; exact v2 j
  · intro i hi
    have h1 : i ∉ rg e1 := fun h => hi (sub1 h)
    have h2 : i ∉ rg e2 := fun h => hi (sub2 h)
    simp only [h1, h2, ite_false, Function.comp, ρ0 i hi]; exact hz i hi
  · exact back _ ((mem_rg _ _).2 ⟨a, rfl⟩)
  · exact back _ ((mem_rg _ _).2 ⟨b, rfl⟩)
  · intro h; exact hab (e.injective ((σ1 * σ2)⁻¹.injective h))
  · rcases hδ with h | h
    · exact Or.inl h
    · right
      simpa [Equiv.Perm.mul_apply, hσ0] using h

theorem good_all (n : ℕ) : 1 ≤ n → ∀ (e : Fin n ↪ ι) (f : ι → ℝ) (y : Fin n → ℝ), Antitone y →
    Dom (f ∘ e) y → Good n (Nat.clog 2 n) (n - 1) e f y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn e f y hy hD
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      refine ⟨1, f, by simp, ?_, by simp, ?_⟩
      · intro j
        have := hD.2
        obtain rfl : j = 0 := Subsingleton.elim _ _
        simpa [ps] using this.symm
      · simpa using ReachOn.refl f
    · obtain ⟨σ, g, p, q, δ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := good_step h ih e f y hy hD
      refine ⟨σ, g, h1, h2, h3, ?_⟩
      have r := ReachOn.step (round_tr h4 h5 h6 (x := f ∘ σ) h7) h8
      rw [clog_step h]
      convert r using 1; omega

theorem good1_all {n : ℕ} (hn : 2 ≤ n) (e : Fin n ↪ ι) (f : ι → ℝ) (y : Fin n → ℝ) (hy : Antitone y)
    (hD : Dom (f ∘ e) y) : Good1 n (Nat.clog 2 n - 1) (n - 2) e f y := by
  have := good_step hn (fun m _ hm => good_all m hm) e f y hy hD
  rwa [clog_step hn, Nat.add_sub_cancel]

/-! ## 4. Majorization -/

/-- `y ≺ x` on the set `S`: every sum of `r` entries of `y` is at most some sum of `r` entries of `x`
(so the sum of the `r` largest entries of `y` is at most that of `x`), and the total sums agree. -/
def MajOn (S : Finset ι) (y x : ι → ℝ) : Prop :=
  (∀ s ⊆ S, ∃ t ⊆ S, t.card = s.card ∧ ∑ i ∈ s, y i ≤ ∑ i ∈ t, x i) ∧ ∑ i ∈ S, y i = ∑ i ∈ S, x i

theorem ps_eq_sum {n : ℕ} (u : Fin n → ℝ) (r : ℕ) :
    ps u r = ∑ i ∈ univ.filter (fun i : Fin n => i.val < r), u i := by
  rw [Finset.sum_filter]; rfl

theorem card_lt_filter {n r : ℕ} (h : r ≤ n) : (univ.filter (fun i : Fin n => i.val < r)).card = r := by
  have : univ.filter (fun i : Fin n => i.val < r) = univ.map (Fin.castLEEmb h) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, by ext; simp⟩
    · rintro ⟨j, rfl⟩; simp
  rw [this]; simp

/-- For a decreasing sequence no sum of `r` entries exceeds the sum of the first `r`. -/
theorem sum_le_ps {n : ℕ} (u : Fin n → ℝ) (hu : Antitone u) (T : Finset (Fin n)) :
    ∑ i ∈ T, u i ≤ ps u T.card := by
  rcases Nat.eq_zero_or_pos T.card with h | h
  · rw [h, ps_zero, Finset.card_eq_zero.mp h]; simp
  have hTn : T.card ≤ n := by simpa using Finset.card_le_univ T
  set r := T.card with hr
  set I := univ.filter (fun i : Fin n => i.val < r) with hI
  have cI : I.card = r := card_lt_filter hTn
  set v := u ⟨r - 1, by omega⟩ with hv
  rw [ps_eq_sum]
  have h1 : ∑ i ∈ T, (u i - v) ≤ ∑ i ∈ I, (u i - v) := by
    have a1 : ∑ i ∈ T, (u i - v) ≤ ∑ i ∈ T ∩ I, (u i - v) := by
      rw [← Finset.sum_inter_add_sum_sdiff T I]
      have : ∑ i ∈ T \ I, (u i - v) ≤ 0 := by
        refine Finset.sum_nonpos fun i hi => ?_
        have hi := (Finset.mem_sdiff.mp hi).2
        simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        have : u i ≤ v := hu (by rw [Fin.le_def]; simp; omega)
        linarith
      linarith
    refine a1.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i hi _ => ?_)
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have : v ≤ u i := hu (by rw [Fin.le_def]; simp; omega)
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, cI, ← hr] at h1
  linarith

theorem exists_antitone_sort {n : ℕ} (u : Fin n → ℝ) : ∃ π : Equiv.Perm (Fin n), Antitone (u ∘ π) := by
  refine ⟨Tuple.sort (fun i => - u i), fun i j h => ?_⟩
  have := Tuple.monotone_sort (fun i => - u i) h
  simp only [Function.comp] at this ⊢
  linarith

theorem sum_rg {n : ℕ} (e : Fin n ↪ ι) (T : Finset (Fin n)) (x : ι → ℝ) :
    ∑ i ∈ T.map e, x i = ∑ j ∈ T, x (e j) := by rw [Finset.sum_map]

/-- Sorting turns majorization into domination of partial sums. -/
theorem sorted_form (S : Finset ι) (x y : ι → ℝ) (h : MajOn S y x) :
    ∃ (e : Fin S.card ↪ ι) (ρ : Equiv.Perm ι), rg e = S ∧ (∀ i, i ∉ S → ρ i = i) ∧
      Antitone (y ∘ e) ∧ Dom ((x ∘ ρ) ∘ e) (y ∘ e) := by
  let e0 : Fin S.card ↪ ι := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he0 : rg e0 = S := by
    ext i
    rw [mem_rg]
    constructor
    · rintro ⟨j, rfl⟩; exact (S.equivFin.symm j).2
    · intro hi; exact ⟨S.equivFin ⟨i, hi⟩, by simp [e0]⟩
  have inS : ∀ j, e0 j ∈ S := fun j => (S.equivFin.symm j).2
  have outS : ∀ i ∈ S, ∃ j, e0 j = i := fun i hi => ⟨S.equivFin ⟨i, hi⟩, by simp [e0]⟩
  obtain ⟨πy, hy⟩ := exists_antitone_sort (y ∘ e0)
  obtain ⟨πx, hx⟩ := exists_antitone_sort (x ∘ e0)
  let e : Fin S.card ↪ ι := πy.toEmbedding.trans e0
  have he : ∀ j, e j = e0 (πy j) := fun j => rfl
  have hrg : rg e = S := by
    refine Eq.trans ?_ he0; ext i; rw [mem_rg, mem_rg]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨πy.symm j, by simp [he]⟩
  let ρ : Equiv.Perm ι := (πx * πy⁻¹).viaFintypeEmbedding e0
  have hρ : ∀ j, ρ (e j) = e0 (πx j) := fun j => by
    rw [he]
    show (πx * πy⁻¹).viaFintypeEmbedding e0 (e0 (πy j)) = _
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]; simp
  have ex : (x ∘ ρ) ∘ e = (x ∘ e0) ∘ πx := by funext j; simp only [Function.comp, hρ]
  have tot : ∀ (u : ι → ℝ) (π : Equiv.Perm (Fin S.card)), ps ((u ∘ e0) ∘ π) S.card = ∑ i ∈ S, u i := by
    intro u π
    have : ps ((u ∘ e0) ∘ π) S.card = ∑ j, u (e0 (π j)) := by
      unfold ps; exact Finset.sum_congr rfl fun i _ => by simp
    rw [this, Equiv.sum_comp π (fun j => u (e0 j))]
    conv_rhs => rw [← he0]
    rw [rg, sum_rg]
  refine ⟨e, ρ, hrg, ?_, hy, ?_⟩
  · intro i hi
    refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ?_
    rintro ⟨j, rfl⟩; exact hi (inS j)
  · rw [ex]
    have hfin : ps (y ∘ e) S.card = ps ((x ∘ e0) ∘ πx) S.card := by
      rw [tot x πx]; exact (tot y πy).trans h.2
    refine ⟨fun r => ?_, hfin⟩
    rcases Nat.le_total S.card r with hr | hr
    · rw [ps_ge _ hr, ps_ge _ hr]; exact hfin.le
    · set I := univ.filter (fun i : Fin S.card => i.val < r) with hI
      have cI : I.card = r := card_lt_filter hr
      obtain ⟨t, htS, htc, hle⟩ := h.1 (I.map e) (by
        intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        exact inS (πy j))
      rw [Finset.card_map, cI] at htc
      rw [sum_rg] at hle
      let e' : Fin S.card ↪ ι := πx.toEmbedding.trans e0
      have he' : ∀ j, e' j = e0 (πx j) := fun j => rfl
      let T : Finset (Fin S.card) := univ.filter (fun j => e' j ∈ t)
      have hT : T.map e' = t := by
        ext i
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hi
          obtain ⟨j, rfl⟩ := outS i (htS hi)
          exact ⟨πx.symm j, by simpa [he'] using hi, by simp [he']⟩
      have cT : T.card = r := by rw [← htc, ← hT, Finset.card_map]
      have hT2 : ∑ i ∈ t, x i = ∑ j ∈ T, ((x ∘ e0) ∘ πx) j := by rw [← hT, sum_rg]; rfl
      have := sum_le_ps _ hx T
      rw [cT] at this
      rw [ps_eq_sum]
      calc ∑ j ∈ I, (y ∘ e) j ≤ ∑ i ∈ t, x i := hle
        _ ≤ _ := by rw [hT2]; exact this

/-- **Theorem 1.1 on a set of positions.** If `y ≺ x` on `S`, then a rearrangement of `x` inside `S` is carried to
`y` (on `S`) by `⌈log₂ |S|⌉` rounds with at most `|S| - 1` transforms in total. -/
theorem reach_of_majOn (S : Finset ι) (hS : S.Nonempty) (x y : ι → ℝ) (h : MajOn S y x) :
    ∃ (σ : Equiv.Perm ι) (g : ι → ℝ), (∀ i, i ∉ S → σ i = i) ∧ (∀ i ∈ S, g i = y i) ∧ (∀ i, i ∉ S → g i = x i) ∧
      ReachOn S (Nat.clog 2 S.card) (S.card - 1) (x ∘ σ) g := by
  obtain ⟨e, ρ, hrg, hρ, hy, hD⟩ := sorted_form S x y h
  obtain ⟨σ, g, h1, h2, h3, h4⟩ := good_all S.card (Finset.card_pos.mpr hS) e (x ∘ ρ) (y ∘ e) hy hD
  rw [hrg] at h1 h3 h4
  refine ⟨ρ * σ, g, ?_, ?_, ?_, h4⟩
  · intro i hi; rw [Equiv.Perm.mul_apply, h1 i hi, hρ i hi]
  · intro i hi
    rw [← hrg, mem_rg] at hi
    obtain ⟨j, rfl⟩ := hi; exact h2 j
  · intro i hi; rw [h3 i hi]; simp [hρ i hi]


/-! ## 5. Several blocks at the same time -/

/-- The block of positions with label `q`. -/
def blk {κ : Type*} [DecidableEq κ] (π : ι → κ) (q : κ) : Finset ι := univ.filter (fun i => π i = q)

theorem mem_blk {κ : Type*} [DecidableEq κ] (π : ι → κ) (q : κ) (i : ι) : i ∈ blk π q ↔ π i = q := by simp [blk]

theorem reach_blocks_aux {κ : Type*} [DecidableEq κ] (π : ι → κ) (x y : ι → ℝ) (t : ℕ) (Q : Finset κ) :
    (∀ q ∈ Q, (blk π q).Nonempty ∧ MajOn (blk π q) y x ∧ Nat.clog 2 (blk π q).card ≤ t) →
    ∃ (σ : Equiv.Perm ι) (g : ι → ℝ), (∀ i, π (σ i) = π i) ∧ (∀ i, π i ∉ Q → σ i = i) ∧
      (∀ i, π i ∈ Q → g i = y i) ∧ (∀ i, π i ∉ Q → g i = x i) ∧
      ReachOn (univ.filter (fun i => π i ∈ Q)) t (∑ q ∈ Q, ((blk π q).card - 1)) (x ∘ σ) g := by
  induction Q using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1, x, by simp, by simp, by simp, by simp, ?_⟩
    simpa using reach_idle (univ.filter (fun i => π i ∈ (∅ : Finset κ))) t 0 x (Or.inl rfl)
  | insert q Q hq ih =>
    intro h
    obtain ⟨σ2, g2, a2, b2, c2, d2, r2⟩ := ih (fun q' hq' => h q' (Finset.mem_insert_of_mem hq'))
    obtain ⟨hne, hmaj, hcl⟩ := h q (Finset.mem_insert_self _ _)
    obtain ⟨σ1, g1, a1, b1, c1, r1⟩ := reach_of_majOn (blk π q) hne x y hmaj
    have hdis : Disjoint (blk π q) (univ.filter (fun i => π i ∈ Q)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [mem_blk] at h1; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rw [h1] at h2; exact hq h2
    have p1 : ∀ i, π (σ1 i) = π i := by
      intro i
      by_cases hi : i ∈ blk π q
      · have : σ1 i ∈ blk π q := by
          by_contra hn
          have := σ1.injective (a1 _ hn)
          rw [this] at hn; exact hn hi
        rw [mem_blk] at hi this; rw [hi, this]
      · rw [a1 i hi]
    have m1 : ∀ i, i ∉ blk π q ↔ π i ≠ q := fun i => by rw [mem_blk]
    have R := reach_par hdis (r1.pad hcl) r2 (Z := x ∘ (σ1 * σ2))
      (fun i hi => by
        have hi' := (mem_blk _ _ _).1 hi
        simp only [Function.comp, Equiv.Perm.mul_apply]; rw [b2 i (by rw [hi']; exact hq)])
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Function.comp, Equiv.Perm.mul_apply]
        rw [a1 (σ2 i) ((m1 _).2 (by rw [a2]; intro h; rw [h] at hi; exact hq hi))])
    refine ⟨σ1 * σ2, fun i => if i ∈ blk π q then g1 i else if i ∈ univ.filter (fun i => π i ∈ Q) then g2 i
      else (x ∘ ⇑(σ1 * σ2)) i, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 4
    · rw [Finset.sum_insert hq]
      have : univ.filter (fun i => π i ∈ insert q Q) = blk π q ∪ univ.filter (fun i => π i ∈ Q) := by
        ext i; simp [mem_blk]
      rw [this]; exact R
    · intro i; rw [Equiv.Perm.mul_apply, p1, a2]
    · intro i hi
      rw [Finset.mem_insert, not_or] at hi
      rw [Equiv.Perm.mul_apply, b2 i hi.2, a1 i ((m1 i).2 hi.1)]
    · intro i hi
      by_cases h1 : i ∈ blk π q
      · simp only [h1, ite_true]; exact b1 i h1
      · have h2 : π i ∈ Q := (Finset.mem_insert.mp hi).resolve_left ((m1 i).1 h1)
        simp only [h1, h2, ite_false, Finset.mem_filter, Finset.mem_univ, true_and, ite_true]
        exact c2 i h2
    · intro i hi
      rw [Finset.mem_insert, not_or] at hi
      have h1 : i ∉ blk π q := (m1 i).2 hi.1
      simp [h1, hi.2, Equiv.Perm.mul_apply, b2 i hi.2, a1 i h1]

theorem sum_blk {κ : Type*} [DecidableEq κ] (π : ι → κ) :
    ∑ q ∈ univ.image π, ((blk π q).card - 1) = Fintype.card ι - (univ.image π).card := by
  have h1 : ∑ q ∈ univ.image π, (blk π q).card = Fintype.card ι := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (fun i _ => by simp)).symm
  have h2 : ∑ q ∈ univ.image π, (((blk π q).card - 1) + 1) = ∑ q ∈ univ.image π, (blk π q).card := by
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    have : 0 < (blk π (π i)).card := Finset.card_pos.mpr ⟨i, by simp [mem_blk]⟩
    omega
  rw [Finset.sum_add_distrib] at h2
  rw [Finset.sum_const, smul_eq_mul, mul_one, h1] at h2
  omega

/-- **Blockwise version.** If `y ≺ x` on every block of a partition into `p` blocks, each of size at most `2 ^ t`,
then `t` rounds with `n - p` transforms suffice, after a rearrangement of `x` inside the blocks. -/
theorem reach_blocks {κ : Type*} [DecidableEq κ] (π : ι → κ) (x y : ι → ℝ) (t : ℕ)
    (h : ∀ i, MajOn (blk π (π i)) y x) (ht : ∀ i, (blk π (π i)).card ≤ 2 ^ t) :
    ∃ σ : Equiv.Perm ι, (∀ i, π (σ i) = π i) ∧
      ReachOn univ t (Fintype.card ι - (univ.image π).card) (x ∘ σ) y := by
  obtain ⟨σ, g, h1, _, h3, _, h5⟩ := reach_blocks_aux π x y t (univ.image π) (by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨⟨i, by simp [mem_blk]⟩, h i, Nat.clog_le_of_le_pow (ht i)⟩)
  have : g = y := by funext i; exact h3 i (by simp)
  rw [this, sum_blk] at h5
  exact ⟨σ, h1, h5.monoSet (Finset.subset_univ _)⟩

/-- For a target that is constant on the blocks no rearrangement is needed. -/
theorem reach_blocks_const {κ : Type*} [DecidableEq κ] (π : ι → κ) (x y : ι → ℝ) (t : ℕ)
    (h : ∀ i, MajOn (blk π (π i)) y x) (ht : ∀ i, (blk π (π i)).card ≤ 2 ^ t)
    (hc : ∀ i j, π i = π j → y i = y j) :
    ReachOn univ t (Fintype.card ι - (univ.image π).card) x y := by
  obtain ⟨σ, h1, h2⟩ := reach_blocks π x y t h ht
  have h3 := h2.conj σ⁻¹ (fun i hi => absurd (Finset.mem_univ i) hi)
  have e1 : (x ∘ σ) ∘ (σ⁻¹ : Equiv.Perm ι) = x := by funext i; simp
  have e2 : y ∘ (σ⁻¹ : Equiv.Perm ι) = y := by
    funext i
    refine hc _ _ ?_
    have := h1 (σ⁻¹ i)
    simpa using this.symm
  rwa [e1, e2] at h3

/-- A constant vector with the right sum is majorized. -/
theorem majOn_const (S : Finset ι) (x : ι → ℝ) (c : ℝ) (y : ι → ℝ) (hy : ∀ i ∈ S, y i = c)
    (h : ∑ i ∈ S, x i = S.card * c) : MajOn S y x := by
  refine ⟨fun s hs => ?_, by rw [h, Finset.sum_congr rfl hy]; simp⟩
  -- the `r` largest entries: induction on the number of removed entries
  have key : ∀ m, ∀ r, r + m = S.card → ∃ t ⊆ S, t.card = r ∧ (r : ℝ) * c ≤ ∑ i ∈ t, x i := by
    intro m
    induction m with
    | zero => intro r hr; exact ⟨S, le_rfl, by omega, by rw [h, ← hr]; simp⟩
    | succ m ih =>
      intro r hr
      obtain ⟨t, ht, hc, hle⟩ := ih (r+1) (by omega)
      -- remove the smallest entry
      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha, hmin⟩ := t.exists_min_image x hne
      refine ⟨t.erase a, (Finset.erase_subset _ _).trans ht, by rw [Finset.card_erase_of_mem ha]; omega, ?_⟩
      have h1 := Finset.sum_erase_add t x ha
      have h2 : (r : ℝ) * x a ≤ ∑ i ∈ t.erase a, x i := by
        have := Finset.card_nsmul_le_sum (t.erase a) x (x a) (fun i hi => hmin i (Finset.mem_of_mem_erase hi))
        rw [Finset.card_erase_of_mem ha, hc] at this
        simpa using this
      push_cast at hle
      by_cases hx : x a ≤ c
      · linarith
      · push Not at hx
        have : (r : ℝ) * c ≤ r * x a := mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg r)
        linarith
  obtain ⟨t, ht, hc, hle⟩ := key (S.card - s.card) s.card (by
    have := Finset.card_le_card hs; omega)
  refine ⟨t, ht, hc, ?_⟩
  rw [Finset.sum_congr rfl (fun i hi => hy i (hs hi))]
  simpa using hle

theorem blk_unit : blk (fun _ : ι => (0 : Fin 1)) 0 = univ := by ext i; simp [mem_blk]

/-- **Theorem 1.1.** Every `y ≺ x` is reached from a rearrangement of `x` in `⌈log₂ n⌉` rounds with at most `n - 1`
transforms in total. -/
theorem log_rounds [Nonempty ι] (x y : ι → ℝ) (h : MajOn univ y x) :
    ∃ σ : Equiv.Perm ι, ReachOn univ (Nat.clog 2 (Fintype.card ι)) (Fintype.card ι - 1) (x ∘ σ) y := by
  obtain ⟨σ, _, h2⟩ := reach_blocks (fun _ : ι => (0 : Fin 1)) x y (Nat.clog 2 (Fintype.card ι))
    (fun i => by rw [blk_unit]; exact h)
    (fun i => by rw [blk_unit, Finset.card_univ]; exact Nat.le_pow_clog (by norm_num) _)
  refine ⟨σ, ?_⟩
  have : (univ.image (fun _ : ι => (0 : Fin 1))).card = 1 := by
    rw [Finset.image_const Finset.univ_nonempty]; simp
  rwa [this] at h2

/-- The constant vector is reached without any rearrangement. -/
theorem log_rounds_const [Nonempty ι] (x : ι → ℝ) (c : ℝ) (h : ∑ i, x i = Fintype.card ι * c) :
    ReachOn univ (Nat.clog 2 (Fintype.card ι)) (Fintype.card ι - 1) x (fun _ => c) := by
  have h2 := reach_blocks_const (fun _ : ι => (0 : Fin 1)) x (fun _ => c) (Nat.clog 2 (Fintype.card ι))
    (fun i => by rw [blk_unit]; exact majOn_const _ x c _ (fun _ _ => rfl) (by rw [h, Finset.card_univ]))
    (fun i => by rw [blk_unit, Finset.card_univ]; exact Nat.le_pow_clog (by norm_num) _)
    (fun _ _ _ => rfl)
  have : (univ.image (fun _ : ι => (0 : Fin 1))).card = 1 := by
    rw [Finset.image_const Finset.univ_nonempty]; simp
  rwa [this] at h2

/-! ## 6. A fixed order costs at most one more round -/

/-- Every permutation is a product `α β` of two involutions, where `β` either fixes two given points or
exchanges them. -/
theorem two_involutions (π : Equiv.Perm ι) (p q : ι) :
    ∃ α β : Equiv.Perm ι, (∀ i, α (α i) = i) ∧ (∀ i, β (β i) = i) ∧ π = α * β ∧
      ((β p = p ∧ β q = q) ∨ (β p = q ∧ β q = p)) := by
  classical
  -- a base point in every cycle
  have hr : ∃ r : ι → ι, (∀ x, π.SameCycle (r x) x) ∧ (∀ x y, π.SameCycle x y → r x = r y) ∧ r p = p ∧
      (¬ π.SameCycle p q → r q = q) := by
    let s := Equiv.Perm.SameCycle.setoid π
    refine ⟨fun x => if π.SameCycle p x then p else if π.SameCycle q x then q else
      Quotient.out (Quotient.mk s x), ?_, ?_, ?_, ?_⟩
    · intro x
      show π.SameCycle (if _ then _ else _) x
      split_ifs with h1 h2
      · exact h1
      · exact h2
      · exact Quotient.exact (Quotient.out_eq (Quotient.mk s x))
    · intro x y h
      have e1 : π.SameCycle p x ↔ π.SameCycle p y := ⟨fun k => k.trans h, fun k => k.trans h.symm⟩
      have e2 : π.SameCycle q x ↔ π.SameCycle q y := ⟨fun k => k.trans h, fun k => k.trans h.symm⟩
      have e3 : Quotient.mk s x = Quotient.mk s y := Quotient.sound h
      simp only [e1, e2, e3]
    · simp [Equiv.Perm.SameCycle.refl]
    · intro h; simp [h, Equiv.Perm.SameCycle.refl]
  obtain ⟨r, r1, r2, r3, r4⟩ := hr
  choose k hk using r1
  have r5 : ∀ (m : ℤ) x, r ((π ^ m) x) = r x := fun m x => (r2 _ _ ⟨m, rfl⟩).symm
  let ρ : ι → ι := fun x => (π ^ (- k x)) (r x)
  have key : ∀ x (m : ℤ), (π ^ m) (r x) = x → ρ x = (π ^ (-m)) (r x) := by
    intro x m hm
    have h : (π ^ (-m - k x)) ((π ^ (k x)) (r x)) = (π ^ (-m - k x)) ((π ^ m) (r x)) := by rw [hk x, hm]
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add] at h
    have e1 : -m - k x + k x = -m := by ring
    have e2 : -m - k x + m = - k x := by ring
    rw [e1, e2] at h
    exact h.symm
  have shift : ∀ x (m : ℤ), ρ ((π ^ m) x) = (π ^ (-m)) (ρ x) := by
    intro x m
    have : (π ^ (m + k x)) (r ((π ^ m) x)) = (π ^ m) x := by
      rw [r5, zpow_add, Equiv.Perm.mul_apply, hk x]
    rw [key _ _ this, r5]
    show _ = (π ^ (-m)) ((π ^ (- k x)) (r x))
    rw [← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
  have invol : ∀ x, ρ (ρ x) = x := by
    intro x
    show ρ ((π ^ (- k x)) (r x)) = x
    rw [shift]
    have h0 : ρ (r x) = r x := by
      have e : r (r x) = r x := r2 _ _ ⟨k x, hk x⟩
      have := key (r x) 0 (by simp [e])
      simpa [e] using this
    rw [h0, neg_neg, hk x]
  have base : ∀ x, r x = x → ρ x = x := by
    intro x hx
    have := key x 0 (by simp [hx])
    simpa [hx] using this
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ((π ^ m) p = q) ∨ (m = 0 ∧ r q = q) := by
    by_cases h : π.SameCycle p q
    · obtain ⟨m, hm⟩ := h; exact ⟨m, Or.inl hm⟩
    · exact ⟨0, Or.inr ⟨rfl, r4 h⟩⟩
  let βf : ι → ι := fun x => (π ^ m) (ρ x)
  have hβ : Function.Involutive βf := by
    intro x
    show (π ^ m) (ρ ((π ^ m) (ρ x))) = x
    rw [shift, invol, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
  let β := hβ.toPerm
  have hβa : ∀ x, β x = (π ^ m) (ρ x) := fun x => rfl
  have hcomm : ∀ x, β (π x) = π⁻¹ (β x) := by
    intro x
    rw [hβa, hβa]
    have := shift x 1
    rw [zpow_one] at this
    have h2 : π ^ m * π ^ (-1 : ℤ) = π⁻¹ * π ^ m := by group
    rw [this, ← Equiv.Perm.mul_apply, h2, Equiv.Perm.mul_apply]
  refine ⟨π * β, β, ?_, hβ, ?_, ?_⟩
  · intro i
    simp only [Equiv.Perm.mul_apply]
    rw [hcomm]
    have : β (β i) = i := hβ i
    rw [this]; simp
  · ext i
    have : β (β i) = i := hβ i
    simp [Equiv.Perm.mul_apply, this]
  · rcases hm with hm | ⟨rfl, hm⟩
    · right
      refine ⟨by rw [hβa, base p r3, hm], ?_⟩
      rw [hβa, ← hm, shift, base p r3, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
    · left
      exact ⟨by rw [hβa, base p r3]; simp, by rw [hβa, base q hm]; simp⟩

theorem support_even {β : Equiv.Perm ι} (h : ∀ i, β (β i) = i) :
    β.support.card ≤ 2 * (Fintype.card ι / 2) := by
  have h1 : 2 ∣ β.support.card := Equiv.Perm.two_dvd_card_support (by
    ext i; simp [pow_two, Equiv.Perm.mul_apply, h])
  have h2 : β.support.card ≤ Fintype.card ι := Finset.card_le_univ _
  omega

/-- **Theorem 1.2.** Without any rearrangement, `⌈log₂ n⌉ + 1` rounds with at most `2 (n - 1)` transforms suffice. -/
theorem fixed_order (hn : 2 ≤ Fintype.card ι) (x y : ι → ℝ) (h : MajOn univ y x) :
    ReachOn univ (Nat.clog 2 (Fintype.card ι) + 1) (2 * (Fintype.card ι - 1)) x y := by
  classical
  obtain ⟨e, ρ, hrg, _, hy, hD⟩ := sorted_form univ x y h
  obtain ⟨σ, g, p, q, δ, _, h2, _, _, _, h6, h7, h8⟩ :=
    good1_all (by rw [Finset.card_univ]; exact hn) e (x ∘ ρ) (y ∘ e) hy hD
  rw [hrg] at h8
  have hg : g = y := by
    funext i
    have : i ∈ rg e := by rw [hrg]; exact Finset.mem_univ i
    obtain ⟨j, rfl⟩ := (mem_rg _ _).1 this
    exact h2 j
  rw [hg, Finset.card_univ] at h8
  obtain ⟨α, β, a1, b1, hαβ, hpq⟩ := two_involutions (ρ * σ) p q
  have e0 : (x ∘ ρ) ∘ σ = (x ∘ α) ∘ β := by
    have : (x ∘ ρ) ∘ σ = x ∘ (ρ * σ : Equiv.Perm ι) := rfl
    rw [this, hαβ]; rfl
  have r1 : RoundOn univ (Fintype.card ι / 2) x (x ∘ α) :=
    ⟨α, a1, fun i hi => absurd (Finset.mem_univ i) hi, support_even a1,
      fun i => by simp only [Function.comp]; exact Set.right_mem_uIcc,
      fun i => by simp only [Function.comp, a1]; ring⟩
  have r2 : RoundOn univ (Fintype.card ι / 2) (x ∘ α) (tr p q δ ((x ∘ ρ) ∘ σ)) := by
    rw [e0]
    have h7' : δ = 0 ∨ (0 ≤ δ ∧ δ ≤ (x ∘ α) (β p) - (x ∘ α) (β q)) := by
      have : ∀ i, (x ∘ ρ) (σ i) = (x ∘ α) (β i) := fun i => congrFun e0 i
      rwa [this, this] at h7
    set u := x ∘ α with hu
    rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · -- `β` fixes `p` and `q`
      have s1 : ∀ i, β (Equiv.swap p q i) = Equiv.swap p q (β i) := by
        intro i
        by_cases i1 : i = p
        · subst i1; simp [hp, hq]
        · by_cases i2 : i = q
          · subst i2; simp [hp, hq]
          · have j1 : β i ≠ p := fun h => i1 (by rw [← hp] at h; exact β.injective h)
            have j2 : β i ≠ q := fun h => i2 (by rw [← hq] at h; exact β.injective h)
            rw [Equiv.swap_apply_of_ne_of_ne i1 i2, Equiv.swap_apply_of_ne_of_ne j1 j2]
      have s2 : ∀ i, (β * Equiv.swap p q) ((β * Equiv.swap p q) i) = i := fun i => by
        simp [Equiv.Perm.mul_apply, s1, b1]
      refine ⟨β * Equiv.swap p q, s2, fun i hi => absurd (Finset.mem_univ i) hi, support_even s2, ?_, ?_⟩
      · intro i
        rw [Set.mem_uIcc]
        rw [hp, hq] at h7'
        by_cases i1 : i = p
        · subst i1
          simp only [tr, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Function.comp, hp, hq, h6, ite_true, ite_false]
          rcases h7' with h | ⟨h, h'⟩
          · subst h; rcases le_total (u i) (u q) with k | k
            · left; constructor <;> linarith
            · right; constructor <;> linarith
          · right; constructor <;> linarith
        · by_cases i2 : i = q
          · subst i2
            simp only [tr, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Function.comp, hp, hq, i1, ite_true, ite_false]
            rcases h7' with h | ⟨h, h'⟩
            · subst h; rcases le_total (u i) (u p) with k | k
              · left; constructor <;> linarith
              · right; constructor <;> linarith
            · left; constructor <;> linarith
          · simp [tr, i1, i2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne i1 i2, le_total]
      · intro i
        by_cases i1 : i = p
        · subst i1
          simp [tr, Equiv.Perm.mul_apply, hp, hq, h6, h6.symm]
        · by_cases i2 : i = q
          · subst i2; simp [tr, Equiv.Perm.mul_apply, hp, hq, i1, h6]
          · have j1 : β i ≠ p := fun h => i1 (by rw [← hp] at h; exact β.injective h)
            have j2 : β i ≠ q := fun h => i2 (by rw [← hq] at h; exact β.injective h)
            simp [tr, i1, i2, j1, j2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne i1 i2, b1, add_comm]
    · -- `β` exchanges `p` and `q`
      rw [hp, hq] at h7'
      refine ⟨β, b1, fun i hi => absurd (Finset.mem_univ i) hi, support_even b1, ?_, ?_⟩
      · intro i
        rw [Set.mem_uIcc]
        by_cases i1 : i = p
        · subst i1
          simp only [tr, Function.comp, hp, h6, ite_true, ite_false]
          rcases h7' with h | ⟨h, h'⟩
          · subst h; rcases le_total (u i) (u q) with k | k
            · left; constructor <;> linarith
            · right; constructor <;> linarith
          · left; constructor <;> linarith
        · by_cases i2 : i = q
          · subst i2
            simp only [tr, Function.comp, hq, i1, ite_true, ite_false]
            rcases h7' with h | ⟨h, h'⟩
            · subst h; rcases le_total (u i) (u p) with k | k
              · left; constructor <;> linarith
              · right; constructor <;> linarith
            · right; constructor <;> linarith
          · simp [tr, i1, i2, le_total]
      · intro i
        by_cases i1 : i = p
        · subst i1
          simp [tr, hp, hq, h6, h6.symm]; ring
        · by_cases i2 : i = q
          · subst i2; simp [tr, hp, hq, i1, h6]; ring
          · have j1 : β i ≠ p := fun h => i2 (by rw [← hq] at h; exact β.injective h)
            have j2 : β i ≠ q := fun h => i1 (by rw [← hp] at h; exact β.injective h)
            simp [tr, i1, i2, j1, j2, b1, add_comm]
  have R := ReachOn.step r1 (.step r2 h8)
  have hcl : Nat.clog 2 (Fintype.card ι) - 1 + 1 + 1 = Nat.clog 2 (Fintype.card ι) + 1 := by
    have := Nat.clog_pos (b := 2) (by norm_num) (show 1 < Fintype.card ι by omega); omega
  rw [hcl] at R
  exact R.monoCount (by omega) (Or.inr (by omega))

/-! ## 7. Both numbers are optimal -/

theorem round_support {c : ℕ} {x x' : ι → ℝ} (v : ℝ) (h : RoundOn univ c x x') :
    (univ.filter (fun i => x' i ≠ v)).card ≤ 2 * (univ.filter (fun i => x i ≠ v)).card ∧
    (univ.filter (fun i => x' i ≠ v)).card ≤ (univ.filter (fun i => x i ≠ v)).card + c := by
  obtain ⟨τ, h1, _, h3, h4, _⟩ := h
  set A := univ.filter (fun i => x i ≠ v)
  set A' := univ.filter (fun i => x' i ≠ v)
  have sub : ∀ i ∈ A', i ∉ A → τ i ∈ A := by
    intro i hi hn
    simp only [A, A', Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hn ⊢
    intro h; have := h4 i; rw [hn, h] at this; simp at this; exact hi this
  have himg : (A' \ A).card = ((A' \ A).map τ.toEmbedding).card := by rw [Finset.card_map]
  have hsub : (A' \ A).map τ.toEmbedding ⊆ A := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact sub i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  have h5 : A'.card ≤ A.card + (A' \ A).card := by
    have := Finset.card_le_card (show A' ⊆ A ∪ (A' \ A) by intro i hi; simp [hi])
    exact this.trans (Finset.card_union_le _ _)
  constructor
  · have := Finset.card_le_card hsub; omega
  · have hd : Disjoint (A' \ A) ((A' \ A).map τ.toEmbedding) :=
      Finset.disjoint_of_subset_right hsub Finset.sdiff_disjoint
    have hs : (A' \ A) ∪ ((A' \ A).map τ.toEmbedding) ⊆ τ.support := by
      intro j hj
      rw [Equiv.Perm.mem_support]
      rcases Finset.mem_union.mp hj with hj | hj
      · intro e
        have := sub j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
        rw [e] at this; exact (Finset.mem_sdiff.mp hj).2 this
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        intro e
        have e : i = τ i := by simpa [h1] using e
        have := sub i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
        rw [← e] at this; exact (Finset.mem_sdiff.mp hi).2 this
    have := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hd, ← himg] at this
    omega

theorem reach_support {S : Finset ι} {t m : ℕ} {x z : ι → ℝ} (v : ℝ) (h : ReachOn S t m x z) :
    (univ.filter (fun i => z i ≠ v)).card ≤ 2 ^ t * (univ.filter (fun i => x i ≠ v)).card ∧
    (univ.filter (fun i => z i ≠ v)).card ≤ (univ.filter (fun i => x i ≠ v)).card + m := by
  induction h with
  | refl x => simp
  | @step c t m x x' z h1 _ ih =>
    have := round_support v (h1.mono (Finset.subset_univ _) le_rfl)
    refine ⟨ih.1.trans ?_, by omega⟩
    calc _ ≤ 2 ^ t * (2 * (univ.filter (fun i => x i ≠ v)).card) := Nat.mul_le_mul_left _ this.1
      _ = _ := by ring

/-- The vector `(n - 1, -1, …, -1)`, with the large entry at `i0`. -/
def spike (i0 : ι) : ι → ℝ := fun i => if i = i0 then (Fintype.card ι : ℝ) - 1 else -1

theorem sum_spike (i0 : ι) : ∑ i, spike i0 i = 0 := by
  have : ∀ i, spike i0 i = (if i = i0 then (Fintype.card ι : ℝ) else 0) - 1 := fun i => by
    unfold spike; split_ifs <;> ring
  simp [this, Finset.sum_sub_distrib]

/-- **Lower bounds in Theorem 1.1.** From any arrangement of `(n-1,-1,…,-1)`, the vector `0` needs at least
`⌈log₂ n⌉` rounds and at least `n - 1` transforms. -/
theorem spike_lower (i0 : ι) {t m : ℕ} (h : ReachOn univ t m (spike i0) (fun _ => 0)) :
    Nat.clog 2 (Fintype.card ι) ≤ t ∧ Fintype.card ι - 1 ≤ m := by
  have := reach_support (-1) h
  have h0 : (univ.filter (fun i : ι => (fun _ : ι => (0:ℝ)) i ≠ -1)).card = Fintype.card ι := by
    rw [Finset.filter_true_of_mem (fun i _ => by norm_num), Finset.card_univ]
  have h1 : (univ.filter (fun i : ι => spike i0 i ≠ -1)).card ≤ 1 := by
    have : univ.filter (fun i : ι => spike i0 i ≠ -1) ⊆ {i0} := by
      intro i hi
      by_contra hn
      simp only [Finset.mem_singleton] at hn
      simp [spike, hn] at hi
    simpa using Finset.card_le_card this
  rw [h0] at this
  refine ⟨Nat.clog_le_of_le_pow ?_, by omega⟩
  calc Fintype.card ι ≤ _ := this.1
    _ ≤ 2 ^ t * 1 := Nat.mul_le_mul_left _ h1
    _ = 2 ^ t := by ring

/-! ## 8. Plane rotations -/

open Matrix

/-- The matrix with `co i` in the entry `(i, i)` and `si i` in the entry `(i, τ i)`. -/
def rot (τ : Equiv.Perm ι) (co si : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => (if j = i then co i else 0) + (if j = τ i then si i else 0)

/-- A round of plane rotations: rotations by angles `θ` in at most `c` disjoint coordinate planes `(i, τ i)`,
`co = cos θ`, `si = ± sin θ`; the other coordinates are fixed. -/
def IsRotRound (c : ℕ) (Q : Matrix ι ι ℝ) : Prop :=
  ∃ (τ : Equiv.Perm ι) (co si : ι → ℝ), (∀ i, τ (τ i) = i) ∧ τ.support.card ≤ 2 * c ∧
    (∀ i, co (τ i) = co i) ∧ (∀ i, si (τ i) = - si i) ∧ (∀ i, co i ^ 2 + si i ^ 2 = 1) ∧
    (∀ i, τ i = i → co i = 1) ∧ Q = rot τ co si

/-- Products of `t` rounds with at most `m` plane rotations in total. -/
inductive RotProd : ℕ → ℕ → Matrix ι ι ℝ → Prop
  | one : RotProd 0 0 1
  | mul {c t m : ℕ} {P Q : Matrix ι ι ℝ} : IsRotRound c Q → RotProd t m P → RotProd (t + 1) (c + m) (P * Q)

theorem sum_rot (τ : Equiv.Perm ι) (co si : ι → ℝ) (i : ι) (v : ι → ℝ) :
    ∑ j, rot τ co si i j * v j = co i * v i + si i * v (τ i) := by
  simp [rot, add_mul, Finset.sum_add_distrib]

theorem IsRotRound.orth {c : ℕ} {Q : Matrix ι ι ℝ} (h : IsRotRound c Q) : Q * Qᵀ = 1 := by
  obtain ⟨τ, co, si, h1, _, h3, h4, h5, _, rfl⟩ := h
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [sum_rot]
  have fix : ∀ i, τ i = i → si i = 0 := fun i hi => by have := h4 i; rw [hi] at this; linarith
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    by_cases hi : τ i = i
    · have := h5 i; simp [rot, hi, fix i hi]; rw [fix i hi] at this; nlinarith
    · have hi' : i ≠ τ i := fun h => hi h.symm
      have := h5 i; simp [rot, hi, hi']; nlinarith
  · rw [Matrix.one_apply_ne hij]
    by_cases h : i = τ j
    · subst h
      have hj : j ≠ τ j := fun e => hij e.symm
      simp [rot, h1, hij, h3, h4, hj, hj.symm]; ring
    · have h' : τ i ≠ j := fun e => h (by rw [← e, h1])
      have h'' : τ i ≠ τ j := fun e => hij (τ.injective e)
      simp [rot, hij, h, h', h'']

theorem RotProd.orth {t m : ℕ} {P : Matrix ι ι ℝ} (h : RotProd t m P) : P * Pᵀ = 1 := by
  induction h with
  | one => simp
  | @mul c t m P Q h1 _ ih =>
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, h1.orth, Matrix.one_mul, ih]

theorem diag_rot (M : Matrix ι ι ℝ) (τ : Equiv.Perm ι) (co si : ι → ℝ) (i : ι) :
    (rot τ co si * M * (rot τ co si)ᵀ) i i
      = co i ^ 2 * M i i + co i * si i * (M i (τ i) + M (τ i) i) + si i ^ 2 * M (τ i) (τ i) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_rot]
  have : ∀ k, (M * (rot τ co si)ᵀ) k i = co i * M k i + si i * M k (τ i) := by
    intro k
    rw [Matrix.mul_apply, ← sum_rot τ co si i (fun j => M k j)]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, mul_comm]
  rw [this, this]; ring

/-- In one coordinate plane every value between the two diagonal entries can be produced. -/
theorem plane (a b h z : ℝ) (hz : z ∈ Set.uIcc a b) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c ^ 2 * a + c * s * h + s ^ 2 * b = z := by
  let C : ℝ → ℝ := fun u => (1 - u ^ 2) / (1 + u ^ 2)
  let D : ℝ → ℝ := fun u => 2 * u / (1 + u ^ 2)
  have pos : ∀ u : ℝ, (1 + u ^ 2) ≠ 0 := fun u => by positivity
  have hC : Continuous C := by
    apply Continuous.div (by fun_prop) (by fun_prop) pos
  have hDc : Continuous D := by
    apply Continuous.div (by fun_prop) (by fun_prop) pos
  let G : ℝ → ℝ := fun u => C u ^ 2 * a + C u * D u * h + D u ^ 2 * b
  have hG : Continuous G := by
    have := hC; have := hDc; fun_prop
  have g0 : G 0 = a := by simp [G, C, D]
  have g1 : G 1 = b := by simp [G, C, D]; norm_num
  have := intermediate_value_uIcc (a := (0:ℝ)) (b := 1) hG.continuousOn
  rw [g0, g1] at this
  obtain ⟨u, _, hu⟩ := this hz
  refine ⟨C u, D u, ?_, hu⟩
  have := pos u
  simp only [C, D]
  field_simp
  ring

/-- **Realization.** A round of `T`-transforms of the diagonal of any real matrix is induced by a round of
plane rotations with the same pairs. -/
theorem realize_round (M : Matrix ι ι ℝ) {c : ℕ} {x' : ι → ℝ} (h : RoundOn univ c (fun i => M i i) x') :
    ∃ Q : Matrix ι ι ℝ, IsRotRound c Q ∧ (fun i => (Q * M * Qᵀ) i i) = x' := by
  obtain ⟨τ, h1, _, h3, h4, h5⟩ := h
  choose C S hCS hval using fun i => plane (M i i) (M (τ i) (τ i)) (M i (τ i) + M (τ i) i) (x' i) (h4 i)
  let r : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have rne : ∀ i, τ i ≠ i → r i < r (τ i) ∨ r (τ i) < r i := fun i hi => by
    rcases lt_trichotomy (r i) (r (τ i)) with h | h | h
    · exact Or.inl h
    · exact absurd (r.injective h).symm hi
    · exact Or.inr h
  let co : ι → ℝ := fun i => if r i < r (τ i) then C i else if r (τ i) < r i then C (τ i) else 1
  let si : ι → ℝ := fun i => if r i < r (τ i) then S i else if r (τ i) < r i then - S (τ i) else 0
  refine ⟨rot τ co si, ⟨τ, co, si, h1, h3, ?_, ?_, ?_, ?_, rfl⟩, ?_⟩
  · intro i
    simp only [co, h1]
    by_cases a : r i < r (τ i)
    · simp [a, not_lt.mpr a.le]
    · by_cases b : r (τ i) < r i <;> simp [a, b]
  · intro i
    simp only [si, h1]
    by_cases a : r i < r (τ i)
    · simp [a, not_lt.mpr a.le]
    · by_cases b : r (τ i) < r i <;> simp [a, b]
  · intro i
    simp only [co, si]
    by_cases a : r i < r (τ i)
    · simpa [a] using hCS i
    · by_cases b : r (τ i) < r i
      · simpa [a, b] using hCS (τ i)
      · simp [a, b]
  · intro i hi; simp [co, hi]
  · funext i
    rw [diag_rot]
    simp only [co, si]
    by_cases hi : τ i = i
    · have := h4 i; rw [hi] at this; simp at this; simp [hi, this]
    · by_cases a : r i < r (τ i)
      · simpa [a] using hval i
      · have b := (rne i hi).resolve_left a
        have k1 := hval (τ i)
        have k2 := h5 i
        have k3 := hCS (τ i)
        rw [h1] at k1
        simp only [a, b, ite_true, ite_false]
        linear_combination - k2 - k1 + (M i i + M (τ i) (τ i)) * k3

/-- Any chain of rounds of `T`-transforms of the diagonal is induced by a product of rounds of rotations. -/
theorem realize {S : Finset ι} {t m : ℕ} {x z : ι → ℝ} (h : ReachOn S t m x z) :
    ∀ M : Matrix ι ι ℝ, (fun i => M i i) = x → ∃ P : Matrix ι ι ℝ, RotProd t m P ∧ (fun i => (P * M * Pᵀ) i i) = z := by
  induction h with
  | refl x => intro M hM; exact ⟨1, .one, by simpa using hM⟩
  | @step c t m x x' z h1 _ ih =>
    intro M hM
    subst hM
    obtain ⟨Q, hQ, hd⟩ := realize_round M (h1.mono (Finset.subset_univ _) le_rfl)
    obtain ⟨P, hP, hz⟩ := ih (Q * M * Qᵀ) hd
    refine ⟨P * Q, .mul hQ hP, ?_⟩
    rw [← hz]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- A real matrix as a complex one. -/
def cpx (P : Matrix ι ι ℝ) : Matrix ι ι ℂ := P.map Complex.ofReal

/-- For complex `A` with `A + Aᵀ` real (all Hermitian and all real matrices) the diagonal of `P A Pᵀ`, `P` real,
only depends on the real part of `A`. -/
theorem diag_complex (A : Matrix ι ι ℂ) (hA : ∀ i j, (A i j + A j i).im = 0) (P : Matrix ι ι ℝ) (i : ι) :
    (cpx P * A * (cpx P)ᵀ) i i = (((P * A.map Complex.re * Pᵀ) i i : ℝ) : ℂ) := by
  have e1 : (cpx P * A * (cpx P)ᵀ) i i = ∑ k, ∑ l, ((P i k * P i l : ℝ) : ℂ) * A k l := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [cpx, Matrix.transpose_apply]; ring
  have e2 : (P * A.map Complex.re * Pᵀ) i i = ∑ k, ∑ l, (P i k * P i l) * (A k l).re := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Matrix.transpose_apply]; ring
  have e3 : ∑ k, ∑ l, (P i k * P i l) * (A k l).im = 0 := by
    have s : ∑ k, ∑ l, (P i k * P i l) * (A k l).im = ∑ k, ∑ l, (P i k * P i l) * (A l k).im := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have : ∑ k, ∑ l, (P i k * P i l) * (A k l).im + ∑ k, ∑ l, (P i k * P i l) * (A l k).im = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      have := hA k l
      rw [Complex.add_im] at this
      rw [← mul_add, this, mul_zero]
    linarith
  rw [e1, e2]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.re_ofReal_mul]
  · rw [Complex.ofReal_im, ← e3]
    simp only [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.im_ofReal_mul]

theorem matrix_of_reach (A : Matrix ι ι ℂ) (hA : ∀ i j, (A i j + A j i).im = 0) {t m : ℕ} {z : ι → ℝ}
    (h : ReachOn univ t m (fun i => (A i i).re) z) :
    ∃ P : Matrix ι ι ℝ, RotProd t m P ∧ ∀ i, (cpx P * A * (cpx P)ᵀ) i i = (z i : ℂ) := by
  obtain ⟨P, hP, hz⟩ := realize h (A.map Complex.re) (by funext i; simp)
  exact ⟨P, hP, fun i => by rw [diag_complex A hA P i, ← hz]⟩

/-- **Theorem 1.4 (b).** The diagonal of a Hermitian or real matrix is made constant by `⌈log₂ n⌉` rounds with at
most `n - 1` plane rotations. -/
theorem constant_diagonal [Nonempty ι] (A : Matrix ι ι ℂ) (hA : ∀ i j, (A i j + A j i).im = 0) :
    ∃ P : Matrix ι ι ℝ, RotProd (Nat.clog 2 (Fintype.card ι)) (Fintype.card ι - 1) P ∧
      ∀ i, (cpx P * A * (cpx P)ᵀ) i i = (((A.trace).re / Fintype.card ι : ℝ) : ℂ) := by
  refine matrix_of_reach A hA (log_rounds_const _ _ ?_)
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_cancel₀ _ this, Matrix.trace, Complex.re_sum]; rfl

/-- **Theorem 1.4 (c).** If `y` is majorized by the diagonal of `A`, some rearrangement of `y` becomes the diagonal
after `⌈log₂ n⌉` rounds with at most `n - 1` rotations, and `y` itself after `⌈log₂ n⌉ + 1` rounds. -/
theorem prescribed_diagonal [Nonempty ι] (A : Matrix ι ι ℂ) (hA : ∀ i j, (A i j + A j i).im = 0) (y : ι → ℝ)
    (h : MajOn univ y (fun i => (A i i).re)) :
    (∃ (σ : Equiv.Perm ι) (P : Matrix ι ι ℝ), RotProd (Nat.clog 2 (Fintype.card ι)) (Fintype.card ι - 1) P ∧
      ∀ i, (cpx P * A * (cpx P)ᵀ) i i = (y (σ i) : ℂ)) ∧
    (2 ≤ Fintype.card ι → ∃ P : Matrix ι ι ℝ, RotProd (Nat.clog 2 (Fintype.card ι) + 1) (2 * (Fintype.card ι - 1)) P ∧
      ∀ i, (cpx P * A * (cpx P)ᵀ) i i = (y i : ℂ)) := by
  constructor
  · obtain ⟨σ, hσ⟩ := log_rounds _ _ h
    have h3 := hσ.conj σ⁻¹ (fun i hi => absurd (Finset.mem_univ i) hi)
    have e1 : ((fun i => (A i i).re) ∘ σ) ∘ (σ⁻¹ : Equiv.Perm ι) = (fun i => (A i i).re) := by funext i; simp
    rw [e1] at h3
    obtain ⟨P, h1, h2⟩ := matrix_of_reach A hA h3
    exact ⟨σ⁻¹, P, h1, h2⟩
  · intro hn
    exact matrix_of_reach A hA (fixed_order hn _ _ h)

/-- **Theorem 1.4 (a), Schur–Horn in `⌈log₂ n⌉` rounds.** If `d ≺ l`, then with the eigenvalues `l` in a suitable
order, `⌈log₂ n⌉` rounds with at most `n - 1` rotations turn `diag l` into a matrix with diagonal `d`. -/
theorem schur_horn [Nonempty ι] (l d : ι → ℝ) (h : MajOn univ d l) :
    ∃ (σ : Equiv.Perm ι) (P : Matrix ι ι ℝ), RotProd (Nat.clog 2 (Fintype.card ι)) (Fintype.card ι - 1) P ∧
      ∀ i, (P * Matrix.diagonal (l ∘ σ) * Pᵀ) i i = d i := by
  obtain ⟨σ, hσ⟩ := log_rounds _ _ h
  obtain ⟨P, h1, h2⟩ := realize hσ (Matrix.diagonal (l ∘ σ)) (by funext i; simp)
  exact ⟨σ, P, h1, fun i => congrFun h2 i⟩

/-- **Corollary 1.5.** The columns of a real matrix get equal norms after `⌈log₂ n⌉` rounds of rotations from the right. -/
theorem equal_columns [Nonempty ι] {κ : Type*} [Fintype κ] (F : Matrix κ ι ℝ) :
    ∃ P : Matrix ι ι ℝ, RotProd (Nat.clog 2 (Fintype.card ι)) (Fintype.card ι - 1) P ∧
      ∀ j, ∑ i, (F * Pᵀ) i j ^ 2 = (∑ j', ∑ i, F i j' ^ 2) / Fintype.card ι := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : ∀ (G : Matrix κ ι ℝ) j, (Gᵀ * G) j j = ∑ i, G i j ^ 2 := fun G j => by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, pow_two]
  obtain ⟨P, h1, h2⟩ := realize (log_rounds_const (fun j => (Fᵀ * F) j j) ((∑ j', ∑ i, F i j' ^ 2) / Fintype.card ι)
    (by rw [mul_div_cancel₀ _ hn]; exact Finset.sum_congr rfl fun j _ => hd F j)) (Fᵀ * F) rfl
  refine ⟨P, h1, fun j => ?_⟩
  rw [← hd, ← congrFun h2 j, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-! ## 9. Lower bounds for arbitrary unitaries on two coordinates -/

/-- A round of unitaries on at most `c` disjoint pairs of coordinates: `Q` is unitary and `Q i j = 0` unless
`j = i` or `j = τ i`.  One unitary on two coordinates is the case `c = 1`. -/
def IsURound (c : ℕ) (Q : Matrix ι ι ℂ) : Prop :=
  Q * Qᴴ = 1 ∧ ∃ τ : Equiv.Perm ι, (∀ i, τ (τ i) = i) ∧ τ.support.card ≤ 2 * c ∧
    ∀ i j, Q i j ≠ 0 → j = i ∨ j = τ i

inductive UProd : ℕ → ℕ → Matrix ι ι ℂ → Prop
  | one : UProd 0 0 1
  | mul {c t m : ℕ} {P Q : Matrix ι ι ℂ} : IsURound c Q → UProd t m P → UProd (t + 1) (c + m) (P * Q)

theorem cpx_conj (P : Matrix ι ι ℝ) : (cpx P)ᴴ = (cpx P)ᵀ := by
  ext i j; simp [cpx, Matrix.conjTranspose_apply]

theorem IsRotRound.toU {c : ℕ} {Q : Matrix ι ι ℝ} (h : IsRotRound c Q) : IsURound c (cpx Q) := by
  refine ⟨?_, ?_⟩
  · rw [cpx_conj]
    have : cpx Q * (cpx Q)ᵀ = cpx (Q * Qᵀ) := by
      ext i j; simp [cpx, Matrix.mul_apply]
    rw [this, h.orth]; ext i j
    by_cases h : i = j
    · subst h; simp [cpx]
    · simp [cpx, h]
  · obtain ⟨τ, co, si, h1, h2, _, _, _, _, rfl⟩ := h
    refine ⟨τ, h1, h2, fun i j hij => ?_⟩
    by_contra hn
    push Not at hn
    exact hij (by simp [cpx, rot, hn.1, hn.2])

/-- Every product of rounds of rotations is a product of rounds of unitaries. -/
theorem RotProd.toU {t m : ℕ} {P : Matrix ι ι ℝ} (h : RotProd t m P) : UProd t m (cpx P) := by
  induction h with
  | one =>
    have : cpx (1 : Matrix ι ι ℝ) = 1 := by
      ext i j
      by_cases h : i = j
      · subst h; simp [cpx]
      · simp [cpx, h]
    rw [this]; exact .one
  | @mul c t m P Q h1 _ ih =>
    have : cpx (P * Q) = cpx P * cpx Q := by ext i j; simp [cpx, Matrix.mul_apply]
    rw [this]; exact .mul h1.toU ih

theorem UProd.unitary {t m : ℕ} {U : Matrix ι ι ℂ} (h : UProd t m U) : U * Uᴴ = 1 := by
  induction h with
  | one => simp
  | @mul c t m P Q h1 _ ih =>
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, h1.1, Matrix.one_mul, ih]

/-- Identifying the labels of `i` and `τ i` for `c` disjoint pairs removes at most `c` labels. -/
theorem merge (c : ℕ) : ∀ (τ : Equiv.Perm ι), (∀ i, τ (τ i) = i) → τ.support.card ≤ 2 * c → ∀ π : ι → ι,
    ∃ π' : ι → ι, (∀ i j, π i = π j → π' i = π' j) ∧ (∀ i, π' (τ i) = π' i) ∧
      (univ.image π).card ≤ (univ.image π').card + c := by
  induction c with
  | zero =>
    intro τ _ h2 π
    have : τ = 1 := Equiv.Perm.card_support_eq_zero.mp (by omega)
    subst this
    exact ⟨π, fun _ _ h => h, fun _ => rfl, by simp⟩
  | succ c ih =>
    intro τ h1 h2 π
    by_cases hτ : ∀ i, τ i = i
    · exact ⟨π, fun _ _ h => h, fun i => by rw [hτ], by omega⟩
    push Not at hτ
    obtain ⟨p, hp⟩ := hτ
    set q := τ p with hq
    have hqp : τ q = p := h1 p
    have hne : p ≠ q := fun h => hp h.symm
    -- remove the pair `{p, q}` from `τ`
    let τ' : Equiv.Perm ι := τ * Equiv.swap p q
    have t1 : τ' p = p := by simp [τ', Equiv.Perm.mul_apply, hqp]
    have t2 : τ' q = q := by simp [τ', Equiv.Perm.mul_apply, ← hq]
    have t3 : ∀ i, i ≠ p → i ≠ q → τ' i = τ i := fun i h h' => by
      simp [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h h']
    have t4 : ∀ i, τ' (τ' i) = i := by
      intro i
      by_cases i1 : i = p
      · subst i1; rw [t1, t1]
      · by_cases i2 : i = q
        · subst i2; rw [t2, t2]
        · have j1 : τ i ≠ p := fun h => i2 (τ.injective (h.trans hqp.symm))
          have j2 : τ i ≠ q := fun h => i1 (τ.injective (h.trans hq))
          rw [t3 i i1 i2, t3 _ j1 j2, h1]
    have t5 : τ'.support.card ≤ 2 * c := by
      have hsub : τ'.support ⊆ (τ.support.erase p).erase q := by
        intro i hi
        rw [Equiv.Perm.mem_support] at hi
        have i1 : i ≠ p := fun h => hi (by rw [h, t1])
        have i2 : i ≠ q := fun h => hi (by rw [h, t2])
        rw [t3 i i1 i2] at hi
        simp [i1, i2, hi]
      have c1 : p ∈ τ.support := by rw [Equiv.Perm.mem_support]; exact hp
      have c2 : q ∈ τ.support.erase p := by
        rw [Finset.mem_erase, Equiv.Perm.mem_support, hqp]; exact ⟨hne.symm, hne⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem c2, Finset.card_erase_of_mem c1] at this
      omega
    obtain ⟨π1, a1, a2, a3⟩ := ih τ' t4 t5 π
    -- identify the labels of `p` and `q`
    let φ : ι → ι := fun z => if z = π1 q then π1 p else z
    refine ⟨fun i => φ (π1 i), fun i j h => by simp only [a1 i j h], ?_, ?_⟩
    · intro i
      by_cases i1 : i = p
      · subst i1
        show φ (π1 q) = φ (π1 i)
        by_cases h : π1 i = π1 q <;> simp [φ, h]
      · by_cases i2 : i = q
        · subst i2
          show φ (π1 (τ q)) = φ (π1 q)
          rw [hqp]
          by_cases h : π1 p = π1 q <;> simp [φ, h]
        · have := a2 i
          rw [t3 i i1 i2] at this
          show φ (π1 (τ i)) = φ (π1 i)
          rw [this]
    · have : (univ.image π1).erase (π1 q) ⊆ univ.image (fun i => φ (π1 i)) := by
        intro z hz
        rw [Finset.mem_erase, Finset.mem_image] at hz
        obtain ⟨h, i, _, rfl⟩ := hz
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [φ, h]⟩
      have := Finset.card_le_card this
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ q))] at this
      omega

/-- A product of `m` unitaries on two coordinates is block diagonal for a partition into at least `n - m` blocks. -/
theorem UProd.blocks {t m : ℕ} {U : Matrix ι ι ℂ} (h : UProd t m U) :
    ∃ π : ι → ι, (∀ i j, U i j ≠ 0 → π i = π j) ∧ Fintype.card ι ≤ (univ.image π).card + m := by
  induction h with
  | one =>
    refine ⟨id, fun i j h => ?_, by simp⟩
    by_contra hn; exact h (Matrix.one_apply_ne hn)
  | @mul c t m P Q h1 _ ih =>
    obtain ⟨π, a1, a2⟩ := ih
    obtain ⟨_, τ, b1, b2, b3⟩ := h1
    obtain ⟨π', c1, c2, c3⟩ := merge c τ b1 b2 π
    refine ⟨π', fun i j hij => ?_, by omega⟩
    rw [Matrix.mul_apply] at hij
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    have e1 := c1 _ _ (a1 i k (left_ne_zero_of_mul hk))
    rcases b3 k j (right_ne_zero_of_mul hk) with h | h
    · rw [e1, h]
    · rw [e1, h, c2]

theorem unitary_left {U : Matrix ι ι ℂ} (h : U * Uᴴ = 1) : Uᴴ * U = 1 := mul_eq_one_comm.mp h

/-- The trace of a diagonal block does not change. -/
theorem block_trace {U A : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (π : ι → ι) (hπ : ∀ i j, U i j ≠ 0 → π i = π j) (q : ι) :
    ∑ i ∈ blk π q, (U * A * Uᴴ) i i = ∑ i ∈ blk π q, A i i := by
  let E : Matrix ι ι ℂ := Matrix.diagonal (fun i => if π i = q then 1 else 0)
  have hE : ∀ B : Matrix ι ι ℂ, (E * B).trace = ∑ i ∈ blk π q, B i i := by
    intro B
    rw [Matrix.trace, blk, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [E, Matrix.diagonal_mul]
  have comm : E * U = U * E := by
    ext i j
    simp only [E, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : U i j = 0
    · simp [h]
    · rw [hπ i j h]; ring
  rw [← hE, ← hE]
  calc (E * (U * A * Uᴴ)).trace = ((U * (E * A)) * Uᴴ).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, comm]; simp only [Matrix.mul_assoc]
    _ = (Uᴴ * (U * (E * A))).trace := Matrix.trace_mul_comm _ _
    _ = (E * A).trace := by rw [← Matrix.mul_assoc, unitary_left hU, Matrix.one_mul]

/-- Rearrangement inequality for weights in `[0,1]`: a weighted sum with integer total weight `r` is at most the sum
of some `r` entries. -/
theorem weights (B : Finset ι) (l w : ι → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (hB : ∀ i, i ∉ B → w i = 0)
    (r : ℕ) (hr : r ≤ B.card) (hs : ∑ i ∈ B, w i = r) :
    ∃ T ⊆ B, T.card = r ∧ ∑ i ∈ B, w i * l i ≤ ∑ i ∈ T, l i := by
  -- the `r` largest entries and a threshold
  have top : ∀ r ≤ B.card, ∃ T ⊆ B, T.card = r ∧ ∀ i ∈ T, ∀ j ∈ B, j ∉ T → l j ≤ l i := by
    intro r
    induction r with
    | zero => intro _; exact ⟨∅, by simp, by simp, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨T, hT, hc, hle⟩ := ih (by omega)
      have hne : (B \ T).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hT]; omega
      obtain ⟨a, ha, hmax⟩ := (B \ T).exists_max_image l hne
      rw [Finset.mem_sdiff] at ha
      refine ⟨insert a T, Finset.insert_subset ha.1 hT, by rw [Finset.card_insert_of_notMem ha.2, hc], ?_⟩
      intro i hi j hj hjT
      rw [Finset.mem_insert, not_or] at hjT
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hmax j (Finset.mem_sdiff.mpr ⟨hj, hjT.2⟩)
      · exact hle i hi j hj hjT.2
  obtain ⟨T, hT, hc, hle⟩ := top r hr
  refine ⟨T, hT, hc, ?_⟩
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0
    have hT0 : T = ∅ := Finset.card_eq_zero.mp hc
    have hw : ∀ i ∈ B, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp (by simpa using hs)
    rw [hT0, Finset.sum_empty]
    exact (Finset.sum_eq_zero fun i hi => by rw [hw i hi, zero_mul]).le
  · obtain ⟨a, ha, hmin⟩ := T.exists_min_image l (Finset.card_pos.mp (by omega))
    have k1 : ∑ i ∈ B, w i * (l i - l a) ≤ ∑ i ∈ T, (l i - l a) := by
      rw [← Finset.sum_sdiff hT]
      have m1 : ∑ i ∈ B \ T, w i * (l i - l a) ≤ 0 := Finset.sum_nonpos fun i hi => by
        rw [Finset.mem_sdiff] at hi
        exact mul_nonpos_of_nonneg_of_nonpos (h0 i) (by linarith [hle a ha i hi.1 hi.2])
      have m2 : ∑ i ∈ T, w i * (l i - l a) ≤ ∑ i ∈ T, (l i - l a) := Finset.sum_le_sum fun i hi => by
        have := hmin i hi
        nlinarith [h1 i]
      linarith
    have k2 : ∑ i ∈ B, w i * (l i - l a) = ∑ i ∈ B, w i * l i - r * l a := by
      simp only [mul_sub, Finset.sum_sub_distrib]; rw [← Finset.sum_mul, hs]
    have k3 : ∑ i ∈ T, (l i - l a) = ∑ i ∈ T, l i - r * l a := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hc]; simp
    linarith

/-- Schur's inequality on the blocks. -/
theorem block_schur {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (π : ι → ι) (hπ : ∀ i j, U i j ≠ 0 → π i = π j)
    (l d : ι → ℝ) (hd : ∀ i, (U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ) i i = (d i : ℂ)) (q : ι) :
    MajOn (blk π q) d l := by
  have ent : ∀ i, d i = ∑ j, Complex.normSq (U i j) * l j := by
    intro i
    have := hd i
    rw [Matrix.mul_apply] at this
    have e : ∀ j, (U * Matrix.diagonal (fun i => (l i : ℂ))) i j * Uᴴ j i
        = ((Complex.normSq (U i j) * l j : ℝ) : ℂ) := fun j => by
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      simp; ring
    simp only [e] at this
    rw [← Complex.ofReal_sum] at this
    exact (Complex.ofReal_injective this).symm
  have row : ∀ i, ∑ j, Complex.normSq (U i j) = 1 := by
    intro i
    have := congrFun (congrFun hU i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have e : ∀ j, U i j * Uᴴ j i = ((Complex.normSq (U i j) : ℝ) : ℂ) := fun j => by
      rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]; simp; ring
    simp only [e] at this
    rw [← Complex.ofReal_sum] at this
    exact_mod_cast this
  have col : ∀ j, ∑ i, Complex.normSq (U i j) = 1 := by
    intro j
    have := congrFun (congrFun (unitary_left hU) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have e : ∀ i, Uᴴ j i * U i j = ((Complex.normSq (U i j) : ℝ) : ℂ) := fun i => by
      rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]; simp
    simp only [e] at this
    rw [← Complex.ofReal_sum] at this
    exact_mod_cast this
  constructor
  · intro s hs
    let w : ι → ℝ := fun j => ∑ i ∈ s, Complex.normSq (U i j)
    have w0 : ∀ j, 0 ≤ w j := fun j => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have w1 : ∀ j, w j ≤ 1 := fun j => by
      rw [← col j]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => Complex.normSq_nonneg _
    have wB : ∀ j, j ∉ blk π q → w j = 0 := fun j hj => Finset.sum_eq_zero fun i hi => by
      have hi := (mem_blk _ _ _).1 (hs hi)
      by_contra hn
      have : U i j ≠ 0 := fun h => hn (by rw [h]; simp)
      exact hj ((mem_blk _ _ _).2 (by rw [← hπ i j this, hi]))
    have tot : ∑ j ∈ blk π q, w j = s.card := by
      have a1 : ∑ j ∈ blk π q, w j = ∑ j, w j :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj => wB j hj
      rw [a1, Finset.sum_comm, Finset.sum_congr rfl fun i _ => row i]; simp
    obtain ⟨T, hT, hc, hle⟩ := weights (blk π q) l w w0 w1 wB s.card (Finset.card_le_card hs) tot
    refine ⟨T, hT, hc, le_trans (le_of_eq ?_) hle⟩
    have a1 : ∑ j ∈ blk π q, w j * l j = ∑ j, w j * l j :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by rw [wB j hj, zero_mul]
    rw [a1]
    simp only [w, Finset.sum_mul, ent]
    exact Finset.sum_comm
  · have := block_trace (A := Matrix.diagonal (fun i => (l i : ℂ))) hU π hπ q
    simp only [hd, Matrix.diagonal_apply_eq] at this
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum] at this
    exact Complex.ofReal_injective this

/-- **Theorem 1.6 (a).** If unitaries on two coordinates, `m` in number, turn `diag l` into a matrix with
diagonal `d`, then the positions split into at least `n - m` blocks with `d ≺ l` on each block. -/
theorem count_lower {t m : ℕ} {U : Matrix ι ι ℂ} (h : UProd t m U) (l d : ι → ℝ)
    (hd : ∀ i, (U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ) i i = (d i : ℂ)) :
    ∃ π : ι → ι, (∀ q, MajOn (blk π q) d l) ∧ Fintype.card ι ≤ (univ.image π).card + m := by
  obtain ⟨π, h1, h2⟩ := h.blocks
  exact ⟨π, fun q => block_schur h.unitary π h1 l d hd q, h2⟩

/-- **Theorem 1.6 (b).** A partition into `p` blocks of size at most `2 ^ t` with `d ≺ l` on each block gives
`t` rounds with at most `n - p` rotations, for a rearrangement of `l` inside the blocks. -/
theorem count_upper {κ : Type*} [DecidableEq κ] (π : ι → κ) (l d : ι → ℝ) (t : ℕ)
    (h : ∀ i, MajOn (blk π (π i)) d l) (ht : ∀ i, (blk π (π i)).card ≤ 2 ^ t) :
    ∃ (σ : Equiv.Perm ι) (P : Matrix ι ι ℝ), (∀ i, π (σ i) = π i) ∧
      RotProd t (Fintype.card ι - (univ.image π).card) P ∧
      ∀ i, (P * Matrix.diagonal (l ∘ σ) * Pᵀ) i i = d i := by
  obtain ⟨σ, h1, h2⟩ := reach_blocks π l d t h ht
  obtain ⟨P, h3, h4⟩ := realize h2 (Matrix.diagonal (l ∘ σ)) (by funext i; simp)
  exact ⟨σ, P, h1, h3, fun i => congrFun h4 i⟩

/-- **Theorem 1.7 (a).** If `m` unitaries on two coordinates make the diagonal of `A` vanish, then the
diagonal of `A` splits into at least `n - m` blocks of sum zero. -/
theorem hollow_lower {t m : ℕ} {U : Matrix ι ι ℂ} (h : UProd t m U) (A : Matrix ι ι ℂ)
    (hd : ∀ i, (U * A * Uᴴ) i i = 0) :
    ∃ π : ι → ι, (∀ q, ∑ i ∈ blk π q, A i i = 0) ∧ Fintype.card ι ≤ (univ.image π).card + m := by
  obtain ⟨π, h1, h2⟩ := h.blocks
  exact ⟨π, fun q => by rw [← block_trace h.unitary π h1 q]; exact Finset.sum_eq_zero fun i _ => hd i, h2⟩

/-- **Theorem 1.7 (b).** A partition of the diagonal into `p` blocks of sum zero and size at most `2 ^ t`
gives `t` rounds with at most `n - p` rotations that make the diagonal vanish. -/
theorem hollow_upper {κ : Type*} [DecidableEq κ] (A : Matrix ι ι ℂ) (hA : ∀ i j, (A i j + A j i).im = 0)
    (π : ι → κ) (t : ℕ) (h : ∀ i, ∑ j ∈ blk π (π i), A j j = 0) (ht : ∀ i, (blk π (π i)).card ≤ 2 ^ t) :
    ∃ P : Matrix ι ι ℝ, RotProd t (Fintype.card ι - (univ.image π).card) P ∧ ∀ i, (cpx P * A * (cpx P)ᵀ) i i = 0 := by
  obtain ⟨P, h1, h2⟩ := matrix_of_reach A hA (reach_blocks_const π (fun i => (A i i).re) (fun _ => 0) t
    (fun i => majOn_const _ _ 0 _ (fun _ _ => rfl) (by
      rw [mul_zero, ← Complex.re_sum, h i, Complex.zero_re])) ht (fun _ _ _ => rfl))
  exact ⟨P, h1, fun i => by rw [h2 i]; simp⟩

/-- **Theorem 1.4 (d).** For `diag (n-1,-1,…,-1)` unitaries on two coordinates need at least `⌈log₂ n⌉`
rounds and at least `n - 1` factors to make the diagonal vanish. -/
theorem spike_matrix_lower (i0 : ι) {t m : ℕ} {U : Matrix ι ι ℂ} (h : UProd t m U)
    (hd : ∀ i, (U * Matrix.diagonal (fun i => (spike i0 i : ℂ)) * Uᴴ) i i = 0) :
    Nat.clog 2 (Fintype.card ι) ≤ t ∧ Fintype.card ι - 1 ≤ m := by
  -- number of nonzero entries of `U v`
  have grow : ∀ {t m : ℕ} {U : Matrix ι ι ℂ}, UProd t m U → ∀ v : ι → ℂ,
      (univ.filter (fun i => (U *ᵥ v) i ≠ 0)).card ≤ 2 ^ t * (univ.filter (fun i => v i ≠ 0)).card := by
    intro t m U h
    induction h with
    | one => intro v; simp
    | @mul c t m P Q h1 _ ih =>
      intro v
      obtain ⟨_, τ, b1, _, b3⟩ := h1
      have hsub : univ.filter (fun i => (Q *ᵥ v) i ≠ 0) ⊆
          univ.filter (fun i => v i ≠ 0) ∪ (univ.filter (fun i => v i ≠ 0)).map τ.toEmbedding := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ j, Q i j * v j ≠ 0 from hi)
        have hv := right_ne_zero_of_mul hj
        rw [Finset.mem_union]
        rcases b3 i j (left_ne_zero_of_mul hj) with e | e
        · left; subst e; simpa using hv
        · right
          exact Finset.mem_map.mpr ⟨j, by simpa using hv, by subst e; simp [b1]⟩
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_map] at h2
      rw [← Matrix.mulVec_mulVec]
      calc _ ≤ 2 ^ t * (univ.filter (fun i => (Q *ᵥ v) i ≠ 0)).card := ih _
        _ ≤ 2 ^ t * (2 * (univ.filter (fun i => v i ≠ 0)).card) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
  have hcard : (0:ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i0⟩
    exact_mod_cast Fintype.card_pos
  have hU := h.unitary
  have hne : ∀ i, U i i0 ≠ 0 := by
    intro i h0
    have hrow := congrFun (congrFun hU i) i
    have h1 := hd i
    rw [Matrix.mul_apply] at h1 hrow
    have : ∑ j, (U * Matrix.diagonal (fun i => (spike i0 i : ℂ))) i j * Uᴴ j i = - ∑ j, U i j * Uᴴ j i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal]
      by_cases hj : j = i0
      · subst hj; rw [h0]; simp
      · simp [spike, hj]
    rw [this, hrow, Matrix.one_apply_eq] at h1
    norm_num at h1
  constructor
  · apply Nat.clog_le_of_le_pow
    have := grow h (Pi.single i0 1)
    have e1 : univ.filter (fun i => (U *ᵥ Pi.single i0 1) i ≠ 0) = univ :=
      Finset.filter_true_of_mem fun i _ => by
        have : (U *ᵥ Pi.single i0 1) i = U i i0 := by simp
        rw [this]; exact hne i
    have e2 : (univ.filter (fun i => (Pi.single i0 1 : ι → ℂ) i ≠ 0)).card ≤ 1 := by
      have : univ.filter (fun i => (Pi.single i0 1 : ι → ℂ) i ≠ 0) ⊆ {i0} := by
        intro i hi
        by_contra hn
        simp only [Finset.mem_singleton] at hn
        exact hn (by simpa [Pi.single_apply] using hi)
      simpa using Finset.card_le_card this
    rw [e1, Finset.card_univ] at this
    calc Fintype.card ι ≤ _ := this
      _ ≤ 2 ^ t * 1 := Nat.mul_le_mul_left _ e2
      _ = 2 ^ t := by ring
  · obtain ⟨π, h1, h2⟩ := h.blocks
    have : ∀ i, π i = π i0 := fun i => h1 i i0 (hne i)
    have : (univ.image π).card ≤ 1 := by
      have : univ.image π ⊆ {π i0} := by
        intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; simp [this i]
      simpa using Finset.card_le_card this
    omega

end Main

/-! ## 10. An example -/

/-- For `x = (2,-5,6,-4,8,-7)` two rounds suffice although `⌈log₂ 6⌉ = 3` -/
theorem example_two_rounds :
    ReachOn (univ : Finset (Fin 6)) 2 6 ![2, -5, 6, -4, 8, -7] ![0, 0, 0, 0, 0, 0] := by
  have s1 : RoundOn (univ : Finset (Fin 6)) 3 ![2, -5, 6, -4, 8, -7] ![1, -4, 4, -2, 2, -1] := by
    refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5, by decide, by simp, by decide, ?_, ?_⟩
    · intro i
      have e : (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 : Equiv.Perm (Fin 6)) i = ![1,0,3,2,5,4] i := by
        revert i; decide
      rw [e, Set.mem_uIcc]; fin_cases i <;> norm_num
    · intro i
      have e : (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 : Equiv.Perm (Fin 6)) i = ![1,0,3,2,5,4] i := by
        revert i; decide
      rw [e]; fin_cases i <;> norm_num
  have s2 : RoundOn (univ : Finset (Fin 6)) 3 ![1, -4, 4, -2, 2, -1] ![0, 0, 0, 0, 0, 0] := by
    refine ⟨Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 0, by decide, by simp, by decide, ?_, ?_⟩
    · intro i
      have e : (Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 0 : Equiv.Perm (Fin 6)) i = ![5,2,1,4,3,0] i := by
        revert i; decide
      rw [e, Set.mem_uIcc]; fin_cases i <;> norm_num
    · intro i
      have e : (Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 0 : Equiv.Perm (Fin 6)) i = ![5,2,1,4,3,0] i := by
        revert i; decide
      rw [e]; fin_cases i <;> norm_num
  exact .step s1 (.step s2 (.refl _))

/-- and no proper nonempty part of `x` has sum zero. -/
theorem example_no_zero_sum : ∀ s : Finset (Fin 6), s ≠ ∅ → s ≠ univ →
    ∑ i ∈ s, (![2, -5, 6, -4, 8, -7] : Fin 6 → ℤ) i ≠ 0 := by decide

end ParallelSchurHorn

#print axioms ParallelSchurHorn.log_rounds
#print axioms ParallelSchurHorn.log_rounds_const
#print axioms ParallelSchurHorn.reach_blocks
#print axioms ParallelSchurHorn.fixed_order
#print axioms ParallelSchurHorn.spike_lower
#print axioms ParallelSchurHorn.constant_diagonal
#print axioms ParallelSchurHorn.prescribed_diagonal
#print axioms ParallelSchurHorn.schur_horn
#print axioms ParallelSchurHorn.equal_columns
#print axioms ParallelSchurHorn.count_lower
#print axioms ParallelSchurHorn.count_upper
#print axioms ParallelSchurHorn.hollow_lower
#print axioms ParallelSchurHorn.hollow_upper
#print axioms ParallelSchurHorn.spike_matrix_lower
#print axioms ParallelSchurHorn.example_two_rounds
#print axioms ParallelSchurHorn.example_no_zero_sum
