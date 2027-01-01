/-
How well can a fixed schedule of pairwise averages average?
Formalization of all theorems, corollaries, lemmas and propositions; Lean 4 (v4.37.0-rc2) with Mathlib.
No `sorry`, no extra axioms: see the `#print axioms` lines at the end of the file.

STATUS: checked by the user with Lean 4 and Mathlib (toolchain leanprover/lean4:v4.37.0-rc2), no errors.

Correspondence with the paper:
  Eq. (1.1)  mean_square     Eq. (1.2)  Reach.err_eq
  Theorem 1.1      lower_bound_err, f_ge_rpow      Corollary 1.2   exact_count, count_ge_log, count_gt_log
  Theorem 1.3      err_even, err_odd; number of steps: reach_K      Corollary 1.4   err_even_le, err_odd_le, err_even_clog
  Theorem 1.5 (a)  minimum_even; any set of pairs in a round: reach_part, sq_part     (b)  gap_odd
  k rounds         rounds_bound                    Proposition 1.6   adaptive, one_sided
  Lemma 2.1        levels       Lemma 3.1   K_entry     Lemma 3.2   cnt_sq     n = 3 in Section 7   three_steps
  Proposition 4.1  (a) tight_odd_low   (b) tight_odd_three   (c) tight_6
Not contained: statements quoted from the literature (random pairs, Knoedel graphs, entropy), asymptotic comparisons, numerics.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace FixedSchedule

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The T-transform on the pair `i, j` with weight `s`, as a matrix. -/
noncomputable def tmat (i j : ι) (s : ℝ) : Matrix ι ι ℝ := fun x y =>
  if x = i then (if y = i then 1 - s else 0) + (if y = j then s else 0)
  else if x = j then (if y = i then s else 0) + (if y = j then 1 - s else 0)
  else if x = y then 1 else 0

/-- `Reach N M`: the matrix `M` is a product of `N` T-transforms. -/
inductive Reach : ℕ → Matrix ι ι ℝ → Prop
  | nil : Reach 0 1
  | step {N : ℕ} {M : Matrix ι ι ℝ} (h : Reach N M) (i j : ι) (hij : i ≠ j) (s : ℝ)
      (h0 : 0 ≤ s) (h1 : s ≤ 1) : Reach (N + 1) (tmat i j s * M)

/-- Sum of the squares of the entries. -/
def sq (M : Matrix ι ι ℝ) : ℝ := ∑ x, ∑ y, M x y ^ 2

/-- Squared Frobenius distance to the matrix with all entries `1/n`. -/
noncomputable def err (M : Matrix ι ι ℝ) : ℝ := ∑ x, ∑ y, (M x y - 1 / (Fintype.card ι : ℝ)) ^ 2

theorem tmat_mul (i j : ι) (hij : i ≠ j) (s : ℝ) (M : Matrix ι ι ℝ) (x y : ι) :
    (tmat i j s * M) x y =
      if x = i then (1 - s) * M i y + s * M j y
      else if x = j then s * M i y + (1 - s) * M j y else M x y := by
  rw [Matrix.mul_apply]
  unfold tmat
  by_cases hx : x = i
  · simp [hx, add_mul, Finset.sum_add_distrib, ite_mul]
  · by_cases hx' : x = j
    · simp [hx', hij.symm, add_mul, Finset.sum_add_distrib, ite_mul]
    · simp [hx, hx', ite_mul]

theorem Reach.nonneg {N : ℕ} {M : Matrix ι ι ℝ} (h : Reach N M) : ∀ x y, 0 ≤ M x y := by
  induction h with
  | nil => intro x y; rw [Matrix.one_apply]; split_ifs <;> norm_num
  | step h i j hij s h0 h1 ih =>
    intro x y
    rw [tmat_mul i j hij]
    have := ih i y; have := ih j y; have := ih x y
    have : 0 ≤ 1 - s := by linarith
    split_ifs <;> positivity

theorem Reach.row_sum {N : ℕ} {M : Matrix ι ι ℝ} (h : Reach N M) : ∀ x, ∑ y, M x y = 1 := by
  induction h with
  | nil => intro x; simp [Matrix.one_apply]
  | step h i j hij s h0 h1 ih =>
    intro x
    simp only [tmat_mul i j hij]
    split_ifs
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih, ih]; ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih, ih]; ring
    · exact ih x

theorem Reach.err_eq [Nonempty ι] {N : ℕ} {M : Matrix ι ι ℝ} (h : Reach N M) :
    err M = sq M - 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∀ x, ∑ y, (M x y - 1 / (Fintype.card ι : ℝ)) ^ 2
      = ∑ y, M x y ^ 2 - 1 / (Fintype.card ι : ℝ) := by
    intro x
    have : ∀ y, (M x y - 1 / (Fintype.card ι : ℝ)) ^ 2
        = M x y ^ 2 - 2 / (Fintype.card ι : ℝ) * M x y + 1 / (Fintype.card ι : ℝ) ^ 2 := by
      intro y; field_simp; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h.row_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; ring
  unfold err sq
  simp only [key, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-! ### Theorem 1.1: the lower bound -/

theorem sum_split (i j : ι) (hij : i ≠ j) (f : ι → ℝ) :
    ∑ x, f x = f i + f j + ∑ x ∈ (univ.erase i).erase j, f x := by
  rw [← Finset.add_sum_erase univ f (mem_univ i),
    ← Finset.add_sum_erase (univ.erase i) f (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  ring

/-- One mixed row is, up to the factor `c ≥ 1/2`, at least a weighted mean of the two old rows. -/
theorem mix_sq (p q : ι → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 * ∑ y, p y ^ 2 + b ^ 2 * ∑ y, q y ^ 2 ≤ ∑ y, (a * p y + b * q y) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  have := mul_nonneg (mul_nonneg ha (hp y)) (mul_nonneg hb (hq y))
  nlinarith

/-- Lemma 2.1 (levels). -/
theorem levels {N : ℕ} {M : Matrix ι ι ℝ} (h : Reach N M) :
    ∃ a : ι → ℝ, (∀ x, 0 ≤ a x) ∧ ∑ x, a x = 2 * N ∧
      ∀ x (q : ℕ), (q : ℝ) + 1 - a x ≤ 2 ^ q * ∑ y, M x y ^ 2 := by
  induction h with
  | nil =>
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
    intro x q
    have h1 : ∑ y, (1 : Matrix ι ι ℝ) x y ^ 2 = 1 := by
      simp [Matrix.one_apply]
    rw [h1, mul_one, sub_zero]
    exact_mod_cast Nat.succ_le_of_lt q.lt_two_pow_self
  | @step N M h i j hij s h0 h1 ih =>
    obtain ⟨a, ha0, hasum, ha⟩ := ih
    set c : ℝ := (1 - s) ^ 2 + s ^ 2 with hc
    have hc2 : 1 / 2 ≤ c := by nlinarith [sq_nonneg (1 - 2 * s)]
    have hcpos : 0 < c := by linarith
    set l : ℝ := (1 - s) ^ 2 / c with hl
    have hl0 : 0 ≤ l := by positivity
    have hl1 : 0 ≤ 1 - l := by
      have : 1 - l = s ^ 2 / c := by rw [hl]; field_simp; rw [hc]; ring
      rw [this]; positivity
    have hlc : c * l = (1 - s) ^ 2 := by rw [hl]; field_simp
    have hlc' : c * (1 - l) = s ^ 2 := by rw [mul_sub, hlc, hc]; ring
    refine ⟨fun x => if x = i then 1 + l * a i + (1 - l) * a j
      else if x = j then 1 + (1 - l) * a i + l * a j else a x, ?_, ?_, ?_⟩
    · intro x
      have := ha0 i; have := ha0 j; have := ha0 x
      dsimp only
      split_ifs <;> positivity
    · rw [sum_split i j hij] at hasum ⊢
      have : ∑ x ∈ (univ.erase i).erase j, (if x = i then 1 + l * a i + (1 - l) * a j
          else if x = j then 1 + (1 - l) * a i + l * a j else a x)
          = ∑ x ∈ (univ.erase i).erase j, a x := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [mem_erase] at hx
        rw [if_neg hx.2.1, if_neg hx.1]
      rw [this]
      simp only [if_true, if_neg hij.symm]
      push_cast
      linarith
    · -- the main estimate for a mixed row
      have main : ∀ (u v : ι) (m t : ℝ), 0 ≤ m → 0 ≤ t → m + t = 1 → ∀ (w : ℝ),
          c * m * (∑ y, M u y ^ 2) + c * t * (∑ y, M v y ^ 2) ≤ w → ∀ q : ℕ,
          (q : ℝ) + 1 - (1 + m * a u + t * a v) ≤ 2 ^ q * w := by
        intro u v m t hm ht hmt w hw q
        have hU : 0 ≤ ∑ y, M u y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
        have hV : 0 ≤ ∑ y, M v y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
        have hw0 : 0 ≤ w := le_trans (by positivity) hw
        cases q with
        | zero =>
          have := mul_nonneg hm (ha0 u); have := mul_nonneg ht (ha0 v)
          simp only [Nat.cast_zero, pow_zero]; linarith
        | succ q =>
          have e1 := mul_le_mul_of_nonneg_left (ha u q) hm
          have e2 := mul_le_mul_of_nonneg_left (ha v q) ht
          have e3 : (0:ℝ) ≤ 2 ^ q * (m * (∑ y, M u y ^ 2) + t * (∑ y, M v y ^ 2)) := by positivity
          have e4 : 2 ^ q * (m * (∑ y, M u y ^ 2) + t * (∑ y, M v y ^ 2))
              ≤ 2 * c * (2 ^ q * (m * (∑ y, M u y ^ 2) + t * (∑ y, M v y ^ 2))) := by nlinarith
          have e5 : 2 ^ (q + 1) * (c * m * (∑ y, M u y ^ 2) + c * t * (∑ y, M v y ^ 2))
              ≤ 2 ^ (q + 1) * w := mul_le_mul_of_nonneg_left hw (by positivity)
          rw [pow_succ] at e5 ⊢
          push_cast
          have : m * ((q:ℝ) + 1 - a u) + t * ((q:ℝ) + 1 - a v)
              = (q:ℝ) + 1 - (m * a u + t * a v) := by
            have : t = 1 - m := by linarith
            subst this; ring
          nlinarith
      have hs1 : 0 ≤ 1 - s := by linarith
      have P := h.nonneg
      intro x q
      simp only [tmat_mul i j hij]
      by_cases hx : x = i
      · simp only [hx, if_true]
        apply main i j l (1 - l) hl0 hl1 (by ring)
        rw [hlc, hlc']
        exact mix_sq _ _ (P i) (P j) _ _ hs1 h0
      · by_cases hx' : x = j
        · simp only [hx', if_true, if_neg hij.symm]
          apply main i j (1 - l) l hl1 hl0 (by ring)
          rw [hlc, hlc']
          exact mix_sq _ _ (P i) (P j) _ _ h0 hs1
        · simp only [if_neg hx, if_neg hx']
          exact ha x q

/-- Theorem 1.1, in the form `2^(q+1) ‖M‖² ≥ n(q+2) - 2N` for every `q`. -/
theorem lower_bound {N : ℕ} {M : Matrix ι ι ℝ} (h : Reach N M) (q : ℕ) :
    (Fintype.card ι : ℝ) * (q + 1) - 2 * N ≤ 2 ^ q * sq M := by
  obtain ⟨a, -, hs, ha⟩ := levels h
  have := Finset.sum_le_sum fun x (_ : x ∈ univ) => ha x q
  rw [Finset.sum_sub_distrib, hs, ← Finset.mul_sum] at this
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  unfold sq; linarith

/-- The function `f_n(N) = 2^(-q) (n - r/2)`, `2N = qn + r`. -/
noncomputable def f (n N : ℕ) : ℝ :=
  ((n : ℝ) - ((2 * N % n : ℕ) : ℝ) / 2) / 2 ^ (2 * N / n)

theorem f_le {N : ℕ} {M : Matrix ι ι ℝ} (h : Reach N M) : f (Fintype.card ι) N ≤ sq M := by
  have := lower_bound h (2 * N / Fintype.card ι + 1)
  have e : ((2 * N : ℕ) : ℝ) = (Fintype.card ι : ℝ) * ((2 * N / Fintype.card ι : ℕ) : ℝ)
      + ((2 * N % Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
  unfold f
  rw [div_le_iff₀ (by positivity)]
  rw [pow_succ] at this
  push_cast at this e
  nlinarith

/-- Theorem 1.1. -/
theorem lower_bound_err [Nonempty ι] {N : ℕ} {M : Matrix ι ι ℝ} (h : Reach N M) :
    f (Fintype.card ι) N - 1 ≤ err M := by
  rw [h.err_eq]; linarith [f_le h]

/-- Exact averaging: `2N ≥ nk + 2(n - 2^k)` for every `k` (Corollary 1.2). -/
theorem exact_count [Nonempty ι] {N : ℕ} {M : Matrix ι ι ℝ} (h : Reach N M)
    (hM : ∀ x y, M x y = 1 / (Fintype.card ι : ℝ)) (k : ℕ) :
    (Fintype.card ι : ℝ) * k + 2 * ((Fintype.card ι : ℝ) - 2 ^ k) ≤ 2 * N := by
  have h1 : sq M = 1 := by
    have := h.err_eq
    have h0 : err M = 0 := by simp [err, hM]
    linarith
  have := lower_bound h (k + 1)
  rw [h1, pow_succ] at this
  push_cast at this
  linarith


/-! ### Theorem 1.3: the reflection (Knödel) schedule -/

section Knodel

variable {n : ℕ} [NeZero n]

/-- Average the rows `x` and `c - x` for all `x ∈ S`. -/
noncomputable def part (S : Finset (ZMod n)) (c : ZMod n) (M : Matrix (ZMod n) (ZMod n) ℝ) :
    Matrix (ZMod n) (ZMod n) ℝ := fun x y =>
  if x ∈ S ∨ c - x ∈ S then (M x y + M (c - x) y) / 2 else M x y

/-- One full round: average the rows `x` and `c - x` for all `x`. -/
noncomputable def full (c : ZMod n) (M : Matrix (ZMod n) (ZMod n) ℝ) :
    Matrix (ZMod n) (ZMod n) ℝ := fun x y => (M x y + M (c - x) y) / 2

/-- The reflection used in round `k + 1`: `x ↦ 2^(k+1) - 1 - x`. -/
def ctr (n k : ℕ) : ZMod n := ((2 ^ (k + 1) - 1 : ℕ) : ZMod n)

/-- The matrix of the first `k` rounds. -/
noncomputable def K (n : ℕ) [NeZero n] : ℕ → Matrix (ZMod n) (ZMod n) ℝ
  | 0 => 1
  | k + 1 => full (ctr n k) (K n k)

theorem reach_part {N : ℕ} {M : Matrix (ZMod n) (ZMod n) ℝ} (h : Reach N M) (c : ZMod n)
    (S : Finset (ZMod n)) : (∀ x ∈ S, c - x ∉ S) → Reach (N + S.card) (part S c M) := by
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have : part ∅ c M = M := by ext x y; simp [part]
    rw [this]; exact h
  | @insert a S haS ih =>
    intro hS
    have h1 := hS a (mem_insert_self a S)
    have hne : c - a ≠ a := fun e => h1 (by rw [e]; exact mem_insert_self a S)
    have hcS : c - a ∉ S := fun e => h1 (mem_insert_of_mem e)
    have ih' := ih (fun x hx hx' => hS x (mem_insert_of_mem hx) (mem_insert_of_mem hx'))
    have := ih'.step a (c - a) hne.symm (1/2) (by norm_num) (by norm_num)
    rw [card_insert_of_notMem haS, ← add_assoc]
    convert this using 1
    ext x y
    rw [tmat_mul a (c - a) hne.symm]
    have pa : part S c M a y = M a y := by simp [part, haS, hcS]
    have pb : part S c M (c - a) y = M (c - a) y := by simp [part, haS, hcS]
    rw [pa, pb]
    by_cases hx : x = a
    · subst hx; simp [part]; ring
    · by_cases hx' : x = c - a
      · subst hx'; simp [part, hne]; ring
      · have : c - x ≠ a := fun e => hx' (by rw [← e]; ring)
        simp [part, hx, hx', this]

/-- Representatives of the pairs `{x, c - x}`, `c - x ≠ x`. -/
def reps (c : ZMod n) : Finset (ZMod n) := univ.filter fun x => x.val < (c - x).val

theorem reps_spec (c : ZMod n) : ∀ x ∈ reps c, c - x ∉ reps c := by
  intro x hx hx'
  simp only [reps, mem_filter, mem_univ, true_and, sub_sub_cancel] at hx hx'
  omega

theorem part_reps (c : ZMod n) (M : Matrix (ZMod n) (ZMod n) ℝ) : part (reps c) c M = full c M := by
  ext x y
  unfold part full
  split_ifs with h
  · rfl
  · have : x = c - x := by
      apply ZMod.val_injective n
      simp only [reps, mem_filter, mem_univ, true_and, sub_sub_cancel] at h
      omega
    rw [← this]; ring

theorem card_reps (c : ZMod n) :
    2 * (reps c).card + (univ.filter fun x : ZMod n => c - x = x).card = n := by
  have h1 : (reps c).card = (univ.filter fun x : ZMod n => (c - x).val < x.val).card := by
    apply Finset.card_bij (fun x _ => c - x)
    · intro x hx
      simp only [reps, mem_filter, mem_univ, true_and, sub_sub_cancel] at hx ⊢
      exact hx
    · intro x _ y _ h; exact sub_right_injective h
    · intro x hx
      refine ⟨c - x, ?_, sub_sub_cancel c x⟩
      simp only [reps, mem_filter, mem_univ, true_and, sub_sub_cancel] at hx ⊢
      exact hx
  have h2 : (univ : Finset (ZMod n)).card = n := by rw [Finset.card_univ, ZMod.card]
  have h3 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod n)))
    (fun x => c - x = x)
  have h4 : (univ.filter fun x : ZMod n => ¬ (c - x = x))
      = reps c ∪ univ.filter fun x : ZMod n => (c - x).val < x.val := by
    ext x
    simp only [reps, mem_filter, mem_univ, true_and, mem_union]
    have : c - x = x ↔ (c - x).val = x.val := (ZMod.val_injective n).eq_iff.symm
    rw [this]; omega
  have h5 : Disjoint (reps c) (univ.filter fun x : ZMod n => (c - x).val < x.val) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [reps, mem_filter, mem_univ, true_and] at hx hx'
    omega
  rw [h4, card_union_of_disjoint h5, ← h1] at h3
  omega

theorem parity_ctr (h2 : 2 ∣ n) (k : ℕ) : ZMod.castHom h2 (ZMod 2) (ctr n k) = 1 := by
  unfold ctr
  rw [map_natCast]
  have : (2 ^ (k + 1) - 1 : ℕ) = 2 * (2 ^ k - 1) + 1 := by
    have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega
  rw [this]; push_cast
  have : (2 : ZMod 2) = 0 := by decide
  rw [this]; ring

theorem two_inj (ho : Odd n) : Function.Injective fun x : ZMod n => 2 * x := by
  have : IsUnit (2 : ZMod n) := by
    have := (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 ho)
    simpa using this
  exact this.mul_right_injective

theorem card_reps_ctr (k : ℕ) : (reps (ctr n k)).card = n / 2 := by
  have h := card_reps (ctr n k)
  rcases Nat.even_or_odd n with he | ho
  · have h2 : 2 ∣ n := he.two_dvd
    have : (univ.filter fun x : ZMod n => ctr n k - x = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      have h1 : ctr n k = 2 * x := by linear_combination hx
      have := parity_ctr h2 k
      rw [h1, map_mul] at this
      have h3 : ZMod.castHom h2 (ZMod 2) 2 = 0 := by
        have : (2 : ZMod n) = ((2 : ℕ) : ZMod n) := by norm_num
        rw [this, map_natCast]; decide
      rw [h3, zero_mul] at this
      exact absurd this (by decide)
    rw [this, card_empty] at h
    omega
  · have : (univ.filter fun x : ZMod n => ctr n k - x = x).card = 1 := by
      obtain ⟨x, hx⟩ := Finite.surjective_of_injective (two_inj ho) (ctr n k)
      rw [Finset.card_eq_one]
      refine ⟨x, ?_⟩
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hy; apply two_inj ho; dsimp only at hx ⊢; rw [hx]; linear_combination -hy
      · rintro rfl; dsimp only at hx; rw [← hx]; ring
    rw [this] at h
    obtain ⟨m, hm⟩ := ho
    omega

/-- The first `k` rounds use `k ⌊n/2⌋` T-transforms. -/
theorem reach_K (k : ℕ) : Reach (k * (n / 2)) (K n k) := by
  induction k with
  | zero => rw [zero_mul]; exact Reach.nil
  | succ k ih =>
    have := reach_part ih (ctr n k) (reps (ctr n k)) (reps_spec _)
    rw [part_reps, card_reps_ctr] at this
    rw [Nat.succ_mul]; exact this

/-- Number of `b < 2^k` with `b % 2 = p` and `b ≡ z (mod n)`. -/
def pc (p k : ℕ) (z : ZMod n) : ℝ :=
  ∑ b ∈ range (2 ^ k), if b % 2 = p ∧ (b : ZMod n) = z then 1 else 0

theorem pc_succ (p p' k : ℕ) (hp : p + p' = 1) (z : ZMod n) :
    pc p (k + 1) z = pc p k z + pc p' k (ctr n k - z) := by
  unfold pc
  rw [pow_succ, mul_two, Finset.sum_range_add]
  congr 1
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' : b < 2 ^ k := mem_range.1 hb
  have e : 2 ^ k + (2 ^ k - 1 - b) = 2 ^ (k + 1) - 1 - b := by rw [pow_succ]; omega
  have hle : b ≤ 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
  have par : (2 ^ (k + 1) - 1 - b) % 2 = p ↔ b % 2 = p' := by rw [pow_succ] at *; omega
  have cst : ((2 ^ (k + 1) - 1 - b : ℕ) : ZMod n) = z ↔ (b : ZMod n) = ctr n k - z := by
    rw [Nat.cast_sub hle]; unfold ctr
    constructor <;> intro h
    · rw [← h]; ring
    · rw [h]; ring
  rw [e]
  simp only [par, cst]

/-- Lemma 3.1: the entries of `K n k`. -/
theorem K_entry (k : ℕ) (x y : ZMod n) :
    2 ^ k * K n k x y = pc 0 k (x - y) + pc 1 k (x + y) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul, K, pc, Finset.range_one, Finset.sum_singleton, Matrix.one_apply,
      Nat.zero_mod, Nat.cast_zero]
    have : (0 : ZMod n) = x - y ↔ x = y := by rw [eq_comm, sub_eq_zero]
    simp [this]
  | succ k ih =>
    rw [pc_succ 0 1 k rfl, pc_succ 1 0 k rfl]
    have h1 := ih x
    have h2 := ih (ctr n k - x)
    have e1 : ctr n k - x - y = ctr n k - (x + y) := by ring
    have e2 : ctr n k - x + y = ctr n k - (x - y) := by ring
    rw [e1, e2] at h2
    simp only [K, full, pow_succ]
    linarith

/-- Number of `b < B` with `b ≡ z (mod n)`. -/
def cnt (B : ℕ) (z : ZMod n) : ℝ := ∑ b ∈ range B, if (b : ZMod n) = z then 1 else 0

theorem cnt_self (B : ℕ) : cnt B (B : ZMod n) = ((B / n : ℕ) : ℝ) := by
  have h := Nat.count_modEq_card (r := n) B (Nat.pos_of_ne_zero (NeZero.ne n)) B
  simp only [lt_irrefl, if_false, add_zero] at h
  rw [← h, Nat.count_eq_card_filter_range]
  unfold cnt
  rw [Finset.sum_boole]
  simp only [ZMod.natCast_eq_natCast_iff]

/-- Lemma 3.2. -/
theorem cnt_sq (B : ℕ) : (n : ℝ) * ∑ z : ZMod n, cnt B z ^ 2
    = (B : ℝ) ^ 2 + ((B % n : ℕ) : ℝ) * ((n : ℝ) - ((B % n : ℕ) : ℝ)) := by
  induction B with
  | zero => simp [cnt]
  | succ B ih =>
    have e : ∀ z : ZMod n, cnt (B + 1) z ^ 2
        = cnt B z ^ 2 + if (B : ZMod n) = z then 2 * cnt B z + 1 else 0 := by
      intro z
      unfold cnt
      rw [Finset.sum_range_succ]
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true, cnt_self]
    rw [mul_add, ih]
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hd : (B : ℝ) = n * ((B / n : ℕ) : ℝ) + ((B % n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod B n).symm
    have hlt := Nat.mod_lt B hn
    rcases Nat.lt_or_ge (B % n + 1) n with h | h
    · have : (B + 1) % n = B % n + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt h]
      rw [this]; push_cast; linear_combination (-2 : ℝ) * hd
    · have h' : B % n + 1 = n := by omega
      have : (B + 1) % n = 0 := by
        rw [← Nat.mod_add_div B n, add_right_comm, h', Nat.add_mul_mod_self_left, Nat.mod_self]
      have hr : (n : ℝ) = ((B % n : ℕ) : ℝ) + 1 := by exact_mod_cast h'.symm
      rw [this]; push_cast
      linear_combination (-2 : ℝ) * hd + (((B % n : ℕ) : ℝ) + 1 - 0) * hr

theorem pc_add (k : ℕ) (z : ZMod n) : pc 0 k z + pc 1 k z = cnt (2 ^ k) z := by
  unfold pc cnt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h]

theorem pc_mul (h2 : 2 ∣ n) (k : ℕ) (z w : ZMod n)
    (h : ZMod.castHom h2 (ZMod 2) z = ZMod.castHom h2 (ZMod 2) w) : pc 0 k z * pc 1 k w = 0 := by
  unfold pc
  rw [Finset.sum_mul_sum]
  apply Finset.sum_eq_zero; intro b _
  apply Finset.sum_eq_zero; intro d _
  by_cases hb : b % 2 = 0 ∧ (b : ZMod n) = z
  · by_cases hd : d % 2 = 1 ∧ (d : ZMod n) = w
    · exfalso
      rw [← hb.2, ← hd.2, map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff] at h
      unfold Nat.ModEq at h; omega
    · simp [hd]
  · simp [hb]

theorem sum_sub (g : ZMod n → ℝ) (x : ZMod n) : ∑ y, g (x - y) = ∑ z, g z :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl

theorem sum_add (g : ZMod n → ℝ) (x : ZMod n) : ∑ y, g (x + y) = ∑ z, g z :=
  Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl

theorem sq_expand (k : ℕ) : 4 ^ k * sq (K n k) = (n : ℝ) * ∑ z : ZMod n, pc 0 k z ^ 2
    + n * ∑ z : ZMod n, pc 1 k z ^ 2 + 2 * ∑ x : ZMod n, ∑ y, pc 0 k (x - y) * pc 1 k (x + y) := by
  have e : ∀ x y : ZMod n, 4 ^ k * K n k x y ^ 2 = pc 0 k (x - y) ^ 2 + pc 1 k (x + y) ^ 2
      + 2 * (pc 0 k (x - y) * pc 1 k (x + y)) := by
    intro x y
    have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4, ← mul_pow, K_entry]; ring
  unfold sq
  simp only [Finset.mul_sum, e, Finset.sum_add_distrib]
  simp only [sum_sub (fun z => pc 0 k z ^ 2), sum_add (fun z => pc 1 k z ^ 2)]
  simp [Finset.mul_sum, Finset.sum_const, ZMod.card]

theorem K_err_eq (k : ℕ) : err (K n k) = sq (K n k) - 1 := (reach_K k).err_eq

/-- Theorem 1.3 for even `n`. -/
theorem err_even (h2 : 2 ∣ n) (k : ℕ) : 4 ^ k * err (K n k)
    = ((2 ^ k % n : ℕ) : ℝ) * ((n : ℝ) - ((2 ^ k % n : ℕ) : ℝ)) := by
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have cross : ∑ x : ZMod n, ∑ y, pc 0 k (x - y) * pc 1 k (x + y) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro y _
    apply pc_mul h2
    rw [map_sub, map_add]
    generalize ZMod.castHom h2 (ZMod 2) x = a
    generalize ZMod.castHom h2 (ZMod 2) y = b
    revert a b; decide
  have hs : ∑ z : ZMod n, cnt (2 ^ k) z ^ 2
      = ∑ z : ZMod n, pc 0 k z ^ 2 + ∑ z : ZMod n, pc 1 k z ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro z _
    rw [← pc_add]
    linear_combination 2 * pc_mul h2 k z z rfl
  have h := cnt_sq (n := n) (2 ^ k)
  have := sq_expand (n := n) k
  rw [cross] at this
  rw [hs] at h
  rw [K_err_eq, mul_sub, this, h4]
  push_cast at h ⊢
  linarith

theorem sum_range_two_mul (g : ℕ → ℝ) (m : ℕ) :
    ∑ b ∈ range (2 * m), g b = ∑ j ∈ range m, (g (2 * j) + g (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

theorem pc_double (ho : Odd n) (k : ℕ) (w : ZMod n) :
    pc 0 (k + 1) (2 * w) = cnt (2 ^ k) w ∧ pc 1 (k + 1) (2 * w + 1) = cnt (2 ^ k) w := by
  unfold pc cnt
  rw [pow_succ, mul_comm, sum_range_two_mul, sum_range_two_mul]
  constructor <;>
  · apply Finset.sum_congr rfl
    intro j _
    have h1 : (2 * j) % 2 = 0 := by omega
    have h2 : (2 * j + 1) % 2 = 1 := by omega
    have h3 : (2 * (j : ZMod n) = 2 * w) ↔ (j : ZMod n) = w := (two_inj ho).eq_iff
    simp [h1, h3]

theorem sum_double (ho : Odd n) (g : ZMod n → ℝ) : ∑ z, g z = ∑ w, g (2 * w) :=
  (Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 (two_inj ho)) _ _ fun _ => rfl).symm

theorem sum_double' (ho : Odd n) (g : ZMod n → ℝ) : ∑ z, g z = ∑ w, g (2 * w + 1) := by
  rw [← sum_double ho fun z => g (z + 1)]
  exact (Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl).symm

theorem cnt_total (B : ℕ) : ∑ z : ZMod n, cnt B z = B := by
  unfold cnt; rw [Finset.sum_comm]; simp

/-- Theorem 1.3 for odd `n`. -/
theorem err_odd (ho : Odd n) (k : ℕ) : 4 ^ (k + 1) * err (K n (k + 1))
    = 2 * (((2 ^ k % n : ℕ) : ℝ) * ((n : ℝ) - ((2 ^ k % n : ℕ) : ℝ))) := by
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have cross : ∑ x : ZMod n, ∑ y, pc 0 (k + 1) (x - y) * pc 1 (k + 1) (x + y)
      = (2 ^ k) * 2 ^ k := by
    have e0 : ∑ z : ZMod n, pc 0 (k + 1) z = 2 ^ k := by
      rw [sum_double ho]; simp only [(pc_double ho k _).1, cnt_total]; push_cast; rfl
    have e1 : ∑ z : ZMod n, pc 1 (k + 1) z = 2 ^ k := by
      rw [sum_double' ho]; simp only [(pc_double ho k _).2, cnt_total]; push_cast; rfl
    rw [← e0, Finset.sum_mul, e0]
    simp only [← e1, Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    have hinj : Function.Injective fun p : ZMod n × ZMod n => (p.1 - p.2, p.1 + p.2) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      have ha : a = a' := two_inj ho (by dsimp only; linear_combination h.1 + h.2)
      subst ha
      simp only [Prod.mk.injEq, true_and]
      exact add_left_cancel h.2
    exact Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 hinj) _ _ fun _ => rfl
  have s0 : ∑ z : ZMod n, pc 0 (k + 1) z ^ 2 = ∑ z : ZMod n, cnt (2 ^ k) z ^ 2 := by
    rw [sum_double ho]; simp only [(pc_double ho k _).1]
  have s1 : ∑ z : ZMod n, pc 1 (k + 1) z ^ 2 = ∑ z : ZMod n, cnt (2 ^ k) z ^ 2 := by
    rw [sum_double' ho]; simp only [(pc_double ho k _).2]
  have h := cnt_sq (n := n) (2 ^ k)
  have := sq_expand (n := n) (k + 1)
  rw [cross, s0, s1, h] at this
  have h4' : (4 : ℝ) ^ (k + 1) = 4 * (2 ^ k) ^ 2 := by rw [pow_succ, h4]; ring
  rw [K_err_eq, mul_sub, this, h4']
  push_cast
  ring

theorem mod_mul_le (r m : ℝ) : r * (m - r) ≤ m ^ 2 / 4 := by nlinarith [sq_nonneg (m - 2 * r)]

/-- Corollary 1.4(a): the error is at most `n²/4^(k+1)` (even `n`), `n²/(2·4^k)` (odd `n`). -/
theorem err_even_le (h2 : 2 ∣ n) (k : ℕ) : err (K n k) ≤ (n : ℝ) ^ 2 / 4 ^ (k + 1) := by
  rw [le_div_iff₀ (by positivity), pow_succ]
  have := err_even h2 k; have := mod_mul_le ((2 ^ k % n : ℕ) : ℝ) n
  nlinarith

theorem err_odd_le (ho : Odd n) (k : ℕ) :
    err (K n (k + 1)) ≤ (n : ℝ) ^ 2 / (2 * 4 ^ (k + 1)) := by
  rw [le_div_iff₀ (by positivity)]
  have := err_odd ho k; have := mod_mul_le ((2 ^ k % n : ℕ) : ℝ) n
  nlinarith

/-- Corollary 1.4(b): `⌈log₂ n⌉` rounds leave an error of at most `1/8` for even `n`. -/
theorem err_even_clog (h2 : 2 ∣ n) (k : ℕ) (h1 : n ≤ 2 ^ k) (h3 : 2 ^ k < 2 * n) :
    4 ^ k * err (K n k) = ((2 : ℝ) ^ k - n) * (2 * n - 2 ^ k) ∧ err (K n k) ≤ 1 / 8 := by
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e : 2 ^ k % n = 2 ^ k - n := by
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  have h := err_even h2 k
  rw [e, Nat.cast_sub h1] at h
  push_cast at h
  have h' : 4 ^ k * err (K n k) = ((2 : ℝ) ^ k - n) * (2 * n - 2 ^ k) := by rw [h]; ring
  refine ⟨h', ?_⟩
  have h5 : (4 : ℝ) ^ k * err (K n k) ≤ 4 ^ k * (1 / 8) := by
    rw [h', h4]; nlinarith [sq_nonneg (4 * (n : ℝ) - 3 * 2 ^ k)]
  exact le_of_mul_le_mul_left h5 (by positivity)

/-! ### Theorem 1.5: optimality -/

theorem sq_K_even (h2 : 2 ∣ n) (k : ℕ) (hk : 2 ^ k ≤ n) : sq (K n k) = n / 2 ^ k := by
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have h := err_even h2 k
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  rw [K_err_eq, h4] at h
  have e : ((2 ^ k % n : ℕ) : ℝ) * ((n : ℝ) - ((2 ^ k % n : ℕ) : ℝ)) = 2 ^ k * (n - 2 ^ k) := by
    rcases Nat.lt_or_ge (2 ^ k) n with hl | hl
    · rw [Nat.mod_eq_of_lt hl]; push_cast; ring
    · have : 2 ^ k = n := le_antisymm hk hl
      have h' : (2 : ℝ) ^ k = n := by exact_mod_cast this
      rw [this, Nat.mod_self, h']; simp
  rw [e, mul_assoc] at h
  have := mul_left_cancel₀ hp.ne' h
  rw [eq_div_iff hp.ne']; linarith

theorem row_ge (k : ℕ) (x : ZMod n) : 1 / 2 ^ k ≤ ∑ y, K n k x y ^ 2 := by
  induction k generalizing x with
  | zero => simp [K, Matrix.one_apply]
  | succ k ih =>
    have P := (reach_K (n := n) k).nonneg
    have := mix_sq _ _ (P x) (P (ctr n k - x)) (1/2) (1/2) (by norm_num) (by norm_num)
    have h1 := ih x
    have h2 := ih (ctr n k - x)
    have e : ∑ y, K n (k + 1) x y ^ 2
        = ∑ y, (1 / 2 * K n k x y + 1 / 2 * K n k (ctr n k - x) y) ^ 2 := by
      apply Finset.sum_congr rfl; intro y _; simp only [K, full]; ring
    rw [e]
    have : (1 : ℝ) / 2 ^ (k + 1) = 1 / 2 * (1 / 2 ^ k) := by rw [pow_succ]; field_simp
    rw [this]; linarith

theorem row_eq (h2 : 2 ∣ n) (k : ℕ) (hk : 2 ^ k ≤ n) (x : ZMod n) :
    ∑ y, K n k x y ^ 2 = 1 / 2 ^ k := by
  have h := sq_K_even h2 k hk
  have hs : ∑ x : ZMod n, (∑ y, K n k x y ^ 2 - 1 / 2 ^ k) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    unfold sq at h; rw [h]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.2 (row_ge k x)).1 hs x (mem_univ x)
  linarith

theorem ip_zero (h2 : 2 ∣ n) (k : ℕ) (hk : 2 ^ (k + 1) ≤ n) (x : ZMod n) :
    ∑ y, K n k x y * K n k (ctr n k - x) y = 0 := by
  have hk' : 2 ^ k ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) hk
  have h1 := row_eq h2 (k + 1) hk x
  have e : ∑ y, K n (k + 1) x y ^ 2 = 1 / 4 * ∑ y, K n k x y ^ 2
      + 1 / 4 * ∑ y, K n k (ctr n k - x) y ^ 2
      + 1 / 2 * ∑ y, K n k x y * K n k (ctr n k - x) y := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _; simp only [K, full]; ring
  rw [h1, row_eq h2 k hk', row_eq h2 k hk'] at e
  have : (1 : ℝ) / 2 ^ (k + 1) = 1 / 2 * (1 / 2 ^ k) := by rw [pow_succ]; field_simp
  rw [this] at e; linarith

/-- `j` pairs of round `k + 1` after `k` full rounds. -/
theorem sq_part (h2 : 2 ∣ n) (k : ℕ) (hk : 2 ^ (k + 1) ≤ n) (S : Finset (ZMod n))
    (hS : ∀ x ∈ S, ctr n k - x ∉ S) :
    sq (part S (ctr n k) (K n k)) = ((n : ℝ) - S.card) / 2 ^ k := by
  have hk' : 2 ^ k ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) hk
  have row : ∀ x, ∑ y, part S (ctr n k) (K n k) x y ^ 2
      = 1 / 2 ^ k - (1 / 2 * (1 / 2 ^ k)) * ((if x ∈ S then 1 else 0)
        + (if ctr n k - x ∈ S then 1 else 0)) := by
    intro x
    unfold part
    by_cases h : x ∈ S ∨ ctr n k - x ∈ S
    · simp only [h, if_true]
      have e : ∑ y, ((K n k x y + K n k (ctr n k - x) y) / 2) ^ 2 = 1 / 2 * (1 / 2 ^ k) := by
        have := row_eq h2 (k + 1) hk x
        rw [show (1 : ℝ) / 2 ^ (k + 1) = 1 / 2 * (1 / 2 ^ k) by rw [pow_succ]; field_simp] at this
        rw [← this]; rfl
      rw [e]
      rcases h with h | h
      · simp only [h, if_true, if_neg (hS x h)]; ring
      · have : x ∉ S := fun hx => hS x hx h
        simp only [h, if_true, if_neg this]; ring
    · simp only [h, if_false]
      rw [not_or] at h
      rw [row_eq h2 k hk', if_neg h.1, if_neg h.2]; ring
  unfold sq
  simp only [row, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_sub (fun z => if z ∈ S then (1:ℝ) else 0)]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  field_simp; ring

/-- Theorem 1.5(a): for even `n` and `N ≤ (n/2)⌊log₂ n⌋` the bound `f_n(N)` is attained. -/
theorem optimal_even (h2 : 2 ∣ n) (N : ℕ) (hN : N ≤ n / 2 * Nat.log 2 n) :
    ∃ M : Matrix (ZMod n) (ZMod n) ℝ, Reach N M ∧ sq M = f n N := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨m, hm⟩ := h2
  have hm0 : 0 < m := by omega
  have hnm : n / 2 = m := by omega
  rw [hnm] at hN
  set k := N / m with hk
  set j := N % m with hj
  have hNe : N = k * m + j := by rw [mul_comm]; exact (Nat.div_add_mod N m).symm
  have hjm : j < m := Nat.mod_lt _ hm0
  have hdiv : 2 * N / n = k := by
    have : 2 * N = 2 * j + n * k := by rw [hNe, hm]; ring
    rw [this, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : 2 * N % n = 2 * j := by
    have : 2 * N = 2 * j + n * k := by rw [hNe, hm]; ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hf : f n N = ((n : ℝ) - j) / 2 ^ k := by
    unfold f; rw [hdiv, hmod]; push_cast; ring
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hkl : k ≤ Nat.log 2 n := by
    rw [hk]; exact Nat.div_le_of_le_mul hN
  rcases Nat.lt_or_ge k (Nat.log 2 n) with hlt | hge
  · have hk1 : 2 ^ (k + 1) ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) hlt) hpow
    obtain ⟨S, hSs, hSc⟩ := Finset.exists_subset_card_eq
      (show j ≤ (reps (ctr n k)).card by rw [card_reps_ctr, hnm]; exact hjm.le)
    have hS : ∀ x ∈ S, ctr n k - x ∉ S := fun x hx hx' => reps_spec _ x (hSs hx) (hSs hx')
    refine ⟨part S (ctr n k) (K n k), ?_, ?_⟩
    · have := reach_part (reach_K (n := n) k) (ctr n k) S hS
      rw [hSc, hnm, ← hNe] at this; exact this
    · rw [sq_part ⟨m, hm⟩ k hk1 S hS, hSc, hf]
  · have hkk : k = Nat.log 2 n := le_antisymm hkl hge
    have hj0 : j = 0 := by
      have : k * m + j ≤ m * k := by rw [← hNe, hkk]; exact hN
      have := mul_comm k m; omega
    refine ⟨K n k, ?_, ?_⟩
    · have := reach_K (n := n) k
      rw [hnm] at this; rw [hNe, hj0, add_zero]; exact this
    · rw [sq_K_even ⟨m, hm⟩ k (hkk ▸ hpow), hf, hj0]; simp

/-- Theorem 1.5(b): odd `n`; `k + 1` full rounds miss the bound by `1/2 - (k+1)/2^(k+1)`. -/
theorem gap_odd (ho : Odd n) (k : ℕ) (hk : 2 ^ (k + 1) ≤ n) :
    sq (K n (k + 1)) - f n ((k + 1) * (n / 2)) = 1 / 2 - ((k : ℝ) + 1) / 2 ^ (k + 1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hkn : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h4 : (4 : ℝ) ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) := by rw [← mul_pow]; norm_num
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hl : 2 ^ k < n := lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)) hk
  have h := err_odd ho k
  rw [K_err_eq, Nat.mod_eq_of_lt hl, h4] at h
  push_cast at h
  have hs : sq (K n (k + 1)) = n / 2 ^ (k + 1) + 1 / 2 := by
    rw [pow_succ] at h ⊢
    have h' : (2 ^ k : ℝ) * (4 * (2 ^ k * (sq (K n (k + 1)) - 1))) = 2 ^ k * (2 * (n - 2 ^ k)) := by
      linear_combination h
    have := mul_left_cancel₀ hp.ne' h'
    field_simp; linarith
  obtain ⟨m, hm⟩ := ho
  have h2N : 2 * ((k + 1) * (n / 2)) = (n - (k + 1)) + n * k := by
    have : n / 2 = m := by omega
    rw [this]
    have : 2 * ((k + 1) * m) + (k + 1) = n + n * k := by rw [hm]; ring
    omega
  have hdiv : 2 * ((k + 1) * (n / 2)) / n = k := by
    rw [h2N, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : 2 * ((k + 1) * (n / 2)) % n = n - (k + 1) := by
    rw [h2N, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  unfold f
  rw [hs, hdiv, hmod, Nat.cast_sub (by omega), pow_succ]
  push_cast
  field_simp; ring

end Knodel


/-! ### Comparison with `(n/2) log₂ n` and with `n 4^(-N/n)` -/

theorem two_rpow_neg_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (2 : ℝ) ^ (-t) ≤ 1 - t / 2 := by
  have h := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / 2 : ℝ)) (by norm_num) h0 h1
  have e : (1 + -(1 / 2 : ℝ)) = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
  rw [e, ← Real.rpow_mul (by norm_num)] at h
  rw [show (-1 : ℝ) * t = -t by ring] at h
  linarith

/-- `f_n(N) ≥ n 4^(-N/n)`. -/
theorem f_ge_rpow (n N : ℕ) (hn : 0 < n) : (n : ℝ) * 4 ^ (-((N : ℝ) / n)) ≤ f n N := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set q := 2 * N / n with hq
  set r := 2 * N % n with hr
  have hrn : r < n := Nat.mod_lt _ hn
  have e : 2 * (N : ℝ) = n * q + r := by exact_mod_cast (Nat.div_add_mod (2 * N) n).symm
  have ht1 : (r : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hrn.le
  have h := two_rpow_neg_le (t := (r : ℝ) / n) (by positivity) ht1
  have e2 : (4 : ℝ) ^ (-((N : ℝ) / n)) = 2 ^ (-((r : ℝ) / n)) / 2 ^ q := by
    have : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 q, ← Real.rpow_sub (by norm_num)]
    congr 1
    field_simp; linarith
  unfold f
  rw [← hq, ← hr, e2, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := mul_le_mul_of_nonneg_left h hn'.le
  have e3 : (n : ℝ) * (1 - (r : ℝ) / n / 2) = n - r / 2 := by field_simp
  linarith

/-- The bound of Corollary 1.2 is at least `(n/2) log₂ n`, with equality at powers of two. -/
theorem count_ge_log (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * Real.logb 2 n ≤ n * Nat.log 2 n + 2 * ((n : ℝ) - 2 ^ Nat.log 2 n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set k := Nat.log 2 n with hk
  have h1 : (2 : ℝ) ^ k ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h2 : (n : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le
  set L := Real.logb 2 n with hL
  have hnL : (n : ℝ) = 2 ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hn').symm
  have hkL : (k : ℝ) ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) hn', Real.rpow_natCast]; exact h1
  have hLk : L ≤ k + 1 := by
    rw [hL, Real.logb_le_iff_le_rpow (by norm_num) hn']
    have : (2 : ℝ) ^ ((k : ℝ) + 1) = 2 ^ (k + 1) := by exact_mod_cast Real.rpow_natCast 2 (k + 1)
    rw [this]; exact h2
  have h := two_rpow_neg_le (t := L - k) (by linarith) (by linarith)
  have e : (n : ℝ) * 2 ^ (-(L - k)) = 2 ^ k := by
    nth_rewrite 1 [hnL]
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]; congr 1; ring
  have := mul_le_mul_of_nonneg_left h hn'.le
  rw [e] at this
  nlinarith

theorem count_eq_log (k : ℕ) : ((2 ^ k : ℕ) : ℝ) * Nat.log 2 (2 ^ k)
    + 2 * (((2 ^ k : ℕ) : ℝ) - 2 ^ Nat.log 2 (2 ^ k))
    = ((2 ^ k : ℕ) : ℝ) * Real.logb 2 ((2 ^ k : ℕ) : ℝ) := by
  rw [Nat.log_pow (by norm_num)]
  push_cast
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]; ring

/-- The second inequality of Corollary 1.2 is strict unless `n` is a power of two. -/
theorem count_gt_log (n : ℕ) (hn : 0 < n) (hnp : n ≠ 2 ^ Nat.log 2 n) :
    (n : ℝ) * Real.logb 2 n < n * Nat.log 2 n + 2 * ((n : ℝ) - 2 ^ Nat.log 2 n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set k := Nat.log 2 n with hk
  have h1 : (2 : ℝ) ^ k < n := by
    exact_mod_cast lt_of_le_of_ne (Nat.pow_log_le_self 2 hn.ne') (Ne.symm hnp)
  have h2 : (n : ℝ) < 2 ^ (k + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  set L := Real.logb 2 n with hL
  have hnL : (n : ℝ) = 2 ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hn').symm
  have hkL : (k : ℝ) < L := by
    rw [hL, Real.lt_logb_iff_rpow_lt (by norm_num) hn', Real.rpow_natCast]; exact h1
  have hLk : L < k + 1 := by
    rw [hL, Real.logb_lt_iff_lt_rpow (by norm_num) hn']
    have : (2 : ℝ) ^ ((k : ℝ) + 1) = 2 ^ (k + 1) := by exact_mod_cast Real.rpow_natCast 2 (k + 1)
    rw [this]; exact h2
  have h := _root_.rpow_one_add_lt_one_add_mul_self (s := -(1 / 2 : ℝ)) (p := L - k)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  have e0 : (1 + -(1 / 2 : ℝ)) = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
  rw [e0, ← Real.rpow_mul (by norm_num), show (-1 : ℝ) * (L - k) = -(L - k) by ring] at h
  have e : (n : ℝ) * 2 ^ (-(L - k)) = 2 ^ k := by
    nth_rewrite 1 [hnL]
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]; congr 1; ring
  have := mul_lt_mul_of_pos_left h hn'
  rw [e] at this
  nlinarith

/-- Janzer, Johnson and Leader's lower bound, as a consequence. -/
theorem jjl_lower [Nonempty ι] {N : ℕ} {M : Matrix ι ι ℝ} (h : Reach N M)
    (hM : ∀ x y, M x y = 1 / (Fintype.card ι : ℝ)) :
    (Fintype.card ι : ℝ) / 2 * Real.logb 2 (Fintype.card ι) ≤ N := by
  have := exact_count h hM (Nat.log 2 (Fintype.card ι))
  have := count_ge_log (Fintype.card ι) Fintype.card_pos
  linarith

/-! ### Uncorrelated inputs -/

/-- Section 1: for uncorrelated inputs `m + z i` of variance `σ²` the expected total squared error
is `σ² · err M`. -/
theorem mean_square {Ω : Type*} [Fintype Ω] [Nonempty ι] {N : ℕ} {M : Matrix ι ι ℝ}
    (h : Reach N M) (p : Ω → ℝ) (z : Ω → ι → ℝ) (m σ2 : ℝ)
    (hz : ∀ i j, ∑ ω, p ω * (z ω i * z ω j) = if i = j then σ2 else 0) :
    ∑ ω, p ω * ∑ x, (∑ y, M x y * (m + z ω y)
      - (∑ y, (m + z ω y)) / (Fintype.card ι : ℝ)) ^ 2 = σ2 * err M := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set D : ι → ι → ℝ := fun x y => M x y - 1 / (Fintype.card ι : ℝ) with hD
  have e1 : ∀ ω x, ∑ y, M x y * (m + z ω y) - (∑ y, (m + z ω y)) / (Fintype.card ι : ℝ)
      = ∑ y, D x y * z ω y := by
    intro ω x
    simp only [hD, sub_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, h.row_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp; ring
  simp only [e1]
  have e2 : ∀ x, ∑ ω, p ω * (∑ y, D x y * z ω y) ^ 2 = σ2 * ∑ y, D x y ^ 2 := by
    intro x
    have : ∀ ω, p ω * (∑ y, D x y * z ω y) ^ 2
        = ∑ i, ∑ j, D x i * D x j * (p ω * (z ω i * z ω j)) := by
      intro ω
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    simp only [this]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hz, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
    ring
  simp only [Finset.mul_sum] at *
  rw [Finset.sum_comm]
  simp only [e2]
  unfold err
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]

/-! ### Proposition 1.6: the role of the hypotheses -/

theorem Reach.mul {N N' : ℕ} {A B : Matrix ι ι ℝ} (hA : Reach N A) (hB : Reach N' B) :
    Reach (N + N') (A * B) := by
  induction hA with
  | nil => rw [zero_add, one_mul]; exact hB
  | step h i j hij s h0 h1 ih =>
    rw [Matrix.mul_assoc, Nat.add_right_comm]; exact ih.step i j hij s h0 h1

/-- Proposition 1.6(a): for one given vector, `n - 1` T-transforms suffice. -/
theorem adaptive_aux (μ : ℝ) (m : ℕ) : ∀ x : ι → ℝ, ∑ i, (x i - μ) = 0 →
    (univ.filter fun i => x i ≠ μ).card ≤ m →
    ∃ N, N ≤ m - 1 ∧ ∃ M : Matrix ι ι ℝ, Reach N M ∧ ∀ i, ∑ j, M i j * x j = μ := by
  induction m with
  | zero =>
    intro x _ hc
    refine ⟨0, le_rfl, 1, Reach.nil, fun i => ?_⟩
    have := Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
    rw [Finset.filter_eq_empty_iff] at this
    have := this (mem_univ i)
    simp only [ne_eq, not_not] at this
    simp [Matrix.one_apply, this]
  | succ m ih =>
    intro x hs hc
    by_cases hall : ∀ i, x i = μ
    · exact ⟨0, Nat.zero_le _, 1, Reach.nil, fun i => by simp [Matrix.one_apply, hall i]⟩
    push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    obtain ⟨i, hi⟩ : ∃ i, μ < x i := by
      by_contra hcon
      push Not at hcon
      have := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => sub_nonpos.2 (hcon i)).1 hs i0 (mem_univ _)
      exact hi0 (by linarith)
    obtain ⟨j, hj⟩ : ∃ j, x j < μ := by
      by_contra hcon
      push Not at hcon
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (hcon i)).1 hs i0 (mem_univ _)
      exact hi0 (by linarith)
    have hij : i ≠ j := by rintro rfl; linarith
    have hd : 0 < x i - x j := by linarith
    set s := (x i - μ) / (x i - x j) with hsdef
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hd.le
    have hs1 : s ≤ 1 := by rw [hsdef, div_le_one hd]; linarith
    have hsm : s * (x i - x j) = x i - μ := by rw [hsdef]; field_simp
    set x' : ι → ℝ := fun u => ∑ v, tmat i j s u v * x v with hx'
    have hx'e : ∀ u, x' u = if u = i then μ else if u = j then x i + x j - μ else x u := by
      intro u
      simp only [hx', tmat]
      by_cases hu : u = i
      · simp only [hu, if_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', mem_univ]
        linarith
      · by_cases hu' : u = j
        · simp only [hu', if_true, if_neg hij.symm, add_mul, Finset.sum_add_distrib, ite_mul,
            zero_mul, Finset.sum_ite_eq', mem_univ]
          linarith
        · simp [hu, hu', ite_mul]
    have hsum : ∑ u, (x' u - μ) = 0 := by
      rw [sum_split i j hij] at hs ⊢
      have : ∑ u ∈ (univ.erase i).erase j, (x' u - μ) = ∑ u ∈ (univ.erase i).erase j, (x u - μ) := by
        apply Finset.sum_congr rfl; intro u hu
        simp only [mem_erase] at hu
        rw [hx'e, if_neg hu.2.1, if_neg hu.1]
      rw [this, hx'e i, hx'e j, if_pos rfl, if_neg hij.symm, if_pos rfl]
      linarith
    have hsub : (univ.filter fun u => x' u ≠ μ) ⊆ (univ.filter fun u => x u ≠ μ).erase i := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hu ⊢
      rw [hx'e] at hu
      by_cases h1 : u = i
      · simp [h1] at hu
      · refine ⟨h1, ?_⟩
        by_cases h2 : u = j
        · rw [h2]; exact hj.ne
        · simpa [h1, h2] using hu
    have hmi : i ∈ univ.filter fun u => x u ≠ μ := by simp [hi.ne']
    have hmj : j ∈ (univ.filter fun u => x u ≠ μ).erase i := by simp [hj.ne, hij.symm]
    have hc1 := Finset.card_erase_of_mem hmi
    have hc2 := Finset.card_pos.2 ⟨j, hmj⟩
    have hc3 := Finset.card_le_card hsub
    obtain ⟨N, hN, M, hM, hMx⟩ := ih x' hsum (by omega)
    refine ⟨N + 1, by omega, M * tmat i j s, ?_, ?_⟩
    · have := hM.mul (Reach.nil.step i j hij s hs0 hs1)
      rw [mul_one] at this; exact this
    · intro u
      rw [← hMx u]
      simp only [hx', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      apply Finset.sum_congr rfl; intro w _; ring

theorem adaptive [Nonempty ι] (x : ι → ℝ) : ∃ N, N ≤ Fintype.card ι - 1 ∧
    ∃ M : Matrix ι ι ℝ, Reach N M ∧ ∀ i, ∑ j, M i j * x j = (∑ j, x j) / (Fintype.card ι : ℝ) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply adaptive_aux _ _ x
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; ring
  · exact Finset.card_le_univ _

/-- A general pair update: `x_i ← (1-a) x_i + a x_j`, `x_j ← b x_i + (1-b) x_j`. -/
noncomputable def smat (i j : ι) (a b : ℝ) : Matrix ι ι ℝ := fun x y =>
  if x = i then (if y = i then 1 - a else 0) + (if y = j then a else 0)
  else if x = j then (if y = i then b else 0) + (if y = j then 1 - b else 0)
  else if x = y then 1 else 0

inductive ReachS : ℕ → Matrix ι ι ℝ → Prop
  | nil : ReachS 0 1
  | step {N : ℕ} {M : Matrix ι ι ℝ} (h : ReachS N M) (i j : ι) (hij : i ≠ j) (a b : ℝ)
      (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : ReachS (N + 1) (smat i j a b * M)

theorem smat_mul (i j : ι) (hij : i ≠ j) (a b : ℝ) (M : Matrix ι ι ℝ) (x y : ι) :
    (smat i j a b * M) x y =
      if x = i then (1 - a) * M i y + a * M j y
      else if x = j then b * M i y + (1 - b) * M j y else M x y := by
  rw [Matrix.mul_apply]
  unfold smat
  by_cases hx : x = i
  · simp [hx, add_mul, Finset.sum_add_distrib, ite_mul]
  · by_cases hx' : x = j
    · simp [hx', hij.symm, add_mul, Finset.sum_add_distrib, ite_mul]
    · simp [hx, hx', ite_mul]

theorem collect (o : ι) (S : Finset ι) : o ∉ S → ∃ M : Matrix ι ι ℝ, ReachS S.card M ∧
    (∀ y, M o y = if y ∈ insert o S then 1 / ((S.card : ℝ) + 1) else 0) ∧
    ∀ x, x ∉ insert o S → ∀ y, M x y = if x = y then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1, ReachS.nil, fun y => ?_, fun x _ y => Matrix.one_apply⟩
    simp [Matrix.one_apply, eq_comm]
  | @insert l S hl ih =>
    intro ho
    have hol : o ≠ l := fun e => ho (by rw [e]; exact mem_insert_self _ _)
    obtain ⟨M, hM, h1, h2⟩ := ih fun h => ho (mem_insert_of_mem h)
    have hl' : l ∉ insert o S := by simp [hl, hol.symm]
    have hpos : (0 : ℝ) < (S.card : ℝ) + 2 := by positivity
    have ha0 : (0 : ℝ) ≤ 1 / ((S.card : ℝ) + 2) := by positivity
    have ha1 : (1 : ℝ) / ((S.card : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hpos]; linarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
    refine ⟨smat o l (1 / ((S.card : ℝ) + 2)) 0 * M, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hl]
      exact hM.step o l hol (1 / ((S.card : ℝ) + 2)) 0 ha0 ha1 le_rfl zero_le_one
    · intro y
      rw [smat_mul o l hol, if_pos rfl, h1, h2 l hl', card_insert_of_notMem hl]
      push_cast
      have h3 : (S.card : ℝ) + 1 ≠ 0 := by positivity
      by_cases hy : y ∈ insert o S
      · have hly : l ≠ y := fun e => hl' (by rw [e]; exact hy)
        have : y ∈ insert o (insert l S) := by simp at hy ⊢; tauto
        rw [if_pos hy, if_neg hly, if_pos this]
        field_simp; ring
      · by_cases hly : l = y
        · have : y ∈ insert o (insert l S) := by simp [hly]
          rw [if_neg hy, if_pos hly, if_pos this]; ring
        · have : y ∉ insert o (insert l S) := by
            simp only [mem_insert, not_or] at hy ⊢; exact ⟨hy.1, fun e => hly e.symm, hy.2⟩
          rw [if_neg hy, if_neg hly, if_neg this]; ring
    · intro x hx y
      simp only [mem_insert, not_or] at hx
      rw [smat_mul o l hol, if_neg hx.1, if_neg hx.2.1]
      exact h2 x (by simp [hx.1, hx.2.2]) y

/-- Proposition 1.6(b): without conservation of the sum, `2n - 3` pair updates suffice. -/
theorem one_sided (hn : 2 ≤ Fintype.card ι) : ∃ M : Matrix ι ι ℝ,
    ReachS (2 * Fintype.card ι - 3) M ∧ ∀ x y, M x y = 1 / (Fintype.card ι : ℝ) := by
  obtain ⟨o, l, hol⟩ := Fintype.one_lt_card_iff.1 (show 1 < Fintype.card ι by omega)
  set S : Finset ι := (univ.erase o).erase l with hS
  have hcS : S.card = Fintype.card ι - 2 := by
    rw [hS, card_erase_of_mem (by simp [hol.symm]), card_erase_of_mem (mem_univ _), card_univ]; omega
  have hoS : o ∉ S := by simp [hS]
  have hlS : l ∉ insert o S := by simp [hS, hol.symm]
  obtain ⟨M, hM, h1, h2⟩ := collect o S hoS
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hn1 : (S.card : ℝ) + 1 = Fintype.card ι - 1 := by
    rw [hcS, Nat.cast_sub hn]; push_cast; ring
  have hn2 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  have hb0 : (0 : ℝ) ≤ 1 / Fintype.card ι := by positivity
  have hb1 : (1 : ℝ) / Fintype.card ι ≤ 1 := by
    rw [div_le_one hnR]; exact_mod_cast (by omega : 1 ≤ Fintype.card ι)
  have mix : ∀ y, (1 - 1 / (Fintype.card ι : ℝ)) * M o y + 1 / (Fintype.card ι : ℝ) * M l y
      = 1 / (Fintype.card ι : ℝ) := by
    intro y
    rw [h1, h2 l hlS, hn1]
    by_cases hy : l = y
    · rw [if_pos hy, if_neg (by rw [← hy]; exact hlS)]; ring
    · have : y ∈ insert o S := by
        simp only [hS, mem_insert, mem_erase, mem_univ, and_true]
        by_cases e : y = o
        · exact Or.inl e
        · exact Or.inr ⟨fun e' => hy e'.symm, e⟩
      rw [if_pos this, if_neg hy]; field_simp; ring
  have base : ∃ M : Matrix ι ι ℝ, ReachS (S.card + 1) M ∧
      (∀ y, M o y = 1 / (Fintype.card ι : ℝ)) ∧ ∀ y, M l y = 1 / (Fintype.card ι : ℝ) := by
    refine ⟨smat o l (1 / Fintype.card ι) (1 - 1 / Fintype.card ι) * M, hM.step o l hol (1 / Fintype.card ι) (1 - 1 / Fintype.card ι) hb0 hb1
      (by linarith) (by linarith), fun y => ?_, fun y => ?_⟩
    · rw [smat_mul o l hol, if_pos rfl]; exact mix y
    · rw [smat_mul o l hol, if_neg hol.symm, if_pos rfl, sub_sub_cancel]; exact mix y
  have spread : ∀ T : Finset ι, o ∉ T → ∃ M : Matrix ι ι ℝ, ReachS (S.card + 1 + T.card) M ∧
      (∀ y, M o y = 1 / (Fintype.card ι : ℝ)) ∧ (∀ y, M l y = 1 / (Fintype.card ι : ℝ)) ∧
      ∀ x ∈ T, ∀ y, M x y = 1 / (Fintype.card ι : ℝ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨M, a, b, c⟩ := base
      exact ⟨M, a, b, c, by simp⟩
    | @insert t T ht ih =>
      intro hoT
      have hot : o ≠ t := fun e => hoT (by rw [e]; exact mem_insert_self _ _)
      obtain ⟨M, a, b, c, d⟩ := ih fun h => hoT (mem_insert_of_mem h)
      have key : ∀ x y, (x = o ∨ x = l ∨ x ∈ insert t T) →
          (smat o t 0 1 * M) x y = 1 / (Fintype.card ι : ℝ) := by
        intro x y hx
        rw [smat_mul o t hot]
        by_cases h1 : x = o
        · rw [if_pos h1, b]; ring
        · by_cases h2 : x = t
          · rw [if_neg h1, if_pos h2, b]; ring
          · rw [if_neg h1, if_neg h2]
            rcases hx with hx | hx | hx
            · exact absurd hx h1
            · rw [hx]; exact c y
            · exact d x ((mem_insert.1 hx).resolve_left h2) y
      refine ⟨smat o t 0 1 * M, ?_, fun y => key o y (Or.inl rfl),
        fun y => key l y (Or.inr (Or.inl rfl)), fun x hx y => key x y (Or.inr (Or.inr hx))⟩
      rw [card_insert_of_notMem ht, ← add_assoc]
      exact a.step o t hot 0 1 le_rfl zero_le_one zero_le_one le_rfl
  obtain ⟨M, a, b, c, d⟩ := spread S hoS
  refine ⟨M, ?_, ?_⟩
  · have : 2 * Fintype.card ι - 3 = S.card + 1 + S.card := by omega
    rw [this]; exact a
  · intro x y
    by_cases h1 : x = o
    · rw [h1]; exact b y
    · by_cases h2 : x = l
      · rw [h2]; exact c y
      · exact d x (by simp [hS, h1, h2]) y

/-! ### Supplements -/

/-- Schedules with at most `nk/2` steps, for example `k` rounds of disjoint pairs. -/
theorem rounds_bound {N k : ℕ} {M : Matrix ι ι ℝ} (h : Reach N M)
    (hN : 2 * N ≤ Fintype.card ι * k) : (Fintype.card ι : ℝ) / 2 ^ k ≤ sq M := by
  have h1 := lower_bound h (k + 1)
  have h2 : (2 : ℝ) * N ≤ (Fintype.card ι : ℝ) * k := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity)]
  rw [pow_succ] at h1
  push_cast at h1
  nlinarith

/-- The error form of Theorem 1.5(a): the minimum is `f_n(N) - 1`. -/
theorem minimum_even {n : ℕ} [NeZero n] (h2 : 2 ∣ n) (N : ℕ) (hN : N ≤ n / 2 * Nat.log 2 n) :
    (∃ M : Matrix (ZMod n) (ZMod n) ℝ, Reach N M ∧ err M = f n N - 1) ∧
      ∀ M : Matrix (ZMod n) (ZMod n) ℝ, Reach N M → f n N - 1 ≤ err M := by
  constructor
  · obtain ⟨M, hM, hs⟩ := optimal_even h2 N hN
    exact ⟨M, hM, by rw [hM.err_eq, hs]⟩
  · intro M hM
    have := lower_bound_err hM
    rwa [ZMod.card] at this

/-- Three steps are enough for `n = 3`. -/
theorem three_steps : ∃ M : Matrix (Fin 3) (Fin 3) ℝ, Reach 3 M ∧ ∀ x y, M x y = 1 / 3 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨_, ((Reach.nil.step 0 1 h01 (1/2) (by norm_num) (by norm_num)).step 1 2 h12 (2/3)
    (by norm_num) (by norm_num)).step 0 1 h01 (1/2) (by norm_num) (by norm_num), ?_⟩
  intro x y
  rw [tmat_mul 0 1 h01]
  simp only [tmat_mul 1 2 h12, tmat_mul 0 1 h01, Matrix.one_apply]
  fin_cases x <;> fin_cases y <;> norm_num [Fin.ext_iff]

/-- Integer bookkeeping for schedules with weights `1/2`: all entries are scaled by `2^N`. -/
def zmatrix {m : ℕ} : List (Fin m × Fin m) → Fin m → Fin m → ℤ
  | [] => fun x y => if x = y then 1 else 0
  | (i, j) :: l => fun x y =>
      if x = i ∨ x = j then zmatrix l i y + zmatrix l j y else 2 * zmatrix l x y

theorem reach_z {m : ℕ} (l : List (Fin m × Fin m)) : (∀ p ∈ l, p.1 ≠ p.2) →
    ∃ M : Matrix (Fin m) (Fin m) ℝ, Reach l.length M ∧
      ∀ x y, (2 : ℝ) ^ l.length * M x y = zmatrix l x y := by
  induction l with
  | nil => intro _; exact ⟨1, Reach.nil, fun x y => by simp [zmatrix, Matrix.one_apply]⟩
  | cons p l ih =>
    obtain ⟨i, j⟩ := p
    intro h
    obtain ⟨M, hM, hz⟩ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    have hij : i ≠ j := h (i, j) (List.mem_cons_self ..)
    refine ⟨_, hM.step i j hij (1/2) (by norm_num) (by norm_num), fun x y => ?_⟩
    rw [tmat_mul i j hij, List.length_cons, pow_succ]
    simp only [zmatrix]
    have h1 := hz i y; have h2 := hz j y; have h3 := hz x y
    by_cases a : x = i
    · rw [if_pos a, if_pos (Or.inl a)]; push_cast; linarith
    · by_cases b : x = j
      · rw [if_neg a, if_pos b, if_pos (Or.inr b)]; push_cast; linarith
      · rw [if_neg a, if_neg b, if_neg (by tauto)]; push_cast; linarith

theorem sq_z {m : ℕ} (l : List (Fin m × Fin m)) (h : ∀ p ∈ l, p.1 ≠ p.2) (v : ℤ)
    (hv : ∑ x, ∑ y, zmatrix l x y ^ 2 = v) :
    ∃ M : Matrix (Fin m) (Fin m) ℝ, Reach l.length M ∧ sq M = v / 4 ^ l.length := by
  obtain ⟨M, hM, hz⟩ := reach_z l h
  refine ⟨M, hM, ?_⟩
  rw [eq_div_iff (by positivity), ← hv]
  push_cast
  simp only [← hz, mul_pow]
  unfold sq
  simp only [← Finset.mul_sum]
  rw [← pow_mul, mul_comm _ 2, pow_mul]
  norm_num [mul_comm]

set_option maxRecDepth 100000 in
/-- Proposition 4.1(b): `n = 7`, `N = 9`. -/
theorem tight_7 : ∃ M : Matrix (Fin 7) (Fin 7) ℝ, Reach 9 M ∧ sq M = f 7 9 := by
  obtain ⟨M, hM, hs⟩ := sq_z (m := 7) [(4, 6), (2, 3), (0, 1), (1, 5), (3, 6), (3, 5), (2, 4), (0, 4), (1, 6)]
    (by decide) 327680 (by decide +kernel)
  refine ⟨M, hM, ?_⟩
  rw [hs]; norm_num [f]

set_option maxRecDepth 100000 in
/-- Proposition 4.1(b): `n = 9`, `N = 12`. -/
theorem tight_9 : ∃ M : Matrix (Fin 9) (Fin 9) ℝ, Reach 12 M ∧ sq M = f 9 12 := by
  obtain ⟨M, hM, hs⟩ := sq_z (m := 9) [(0, 3), (1, 5), (2, 7), (4, 8), (0, 8), (5, 7), (4, 6), (3, 4), (6, 7), (1, 2), (2, 8), (0, 5)]
    (by decide) 25165824 (by decide +kernel)
  refine ⟨M, hM, ?_⟩
  rw [hs]; norm_num [f]

set_option maxRecDepth 100000 in
/-- Proposition 4.1(b): `n = 11`, `N = 15`. -/
theorem tight_11 : ∃ M : Matrix (Fin 11) (Fin 11) ℝ, Reach 15 M ∧ sq M = f 11 15 := by
  obtain ⟨M, hM, hs⟩ := sq_z (m := 11) [(6, 10), (4, 7), (2, 5), (0, 3), (1, 9), (7, 8), (5, 6), (3, 4), (1, 2), (0, 10), (8, 9), (6, 7), (4, 5), (2, 3), (0, 1)]
    (by decide) 1879048192 (by decide +kernel)
  refine ⟨M, hM, ?_⟩
  rw [hs]; norm_num [f]

set_option maxRecDepth 100000 in
/-- Proposition 4.1(b): `n = 13`, `N = 18`. -/
theorem tight_13 : ∃ M : Matrix (Fin 13) (Fin 13) ℝ, Reach 18 M ∧ sq M = f 13 18 := by
  obtain ⟨M, hM, hs⟩ := sq_z (m := 13) [(8, 12), (6, 9), (4, 7), (2, 5), (0, 3), (1, 11), (9, 10), (7, 8), (5, 6), (3, 4), (1, 2), (0, 12), (10, 11), (8, 9), (6, 7), (4, 5), (2, 3), (0, 1)]
    (by decide) 137438953472 (by decide +kernel)
  refine ⟨M, hM, ?_⟩
  rw [hs]; norm_num [f]

set_option maxRecDepth 100000 in
/-- Proposition 4.1(c): `n = 6`, `N = 7 > 3 * 2`. -/
theorem tight_6 : ∃ M : Matrix (Fin 6) (Fin 6) ℝ, Reach 7 M ∧ sq M = f 6 7 := by
  obtain ⟨M, hM, hs⟩ := sq_z (m := 6) [(4, 5), (0, 5), (1, 3), (2, 3), (3, 4), (2, 5), (0, 1)]
    (by decide) 20480 (by decide +kernel)
  refine ⟨M, hM, ?_⟩
  rw [hs]; norm_num [f]

/-! ### Direct sums; Proposition 4.1(a), (c) -/

section Blocks

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem reach_inl {N : ℕ} {A : Matrix α α ℝ} (h : Reach N A) :
    Reach N (Matrix.fromBlocks A 0 0 (1 : Matrix β β ℝ)) := by
  induction h with
  | nil => rw [Matrix.fromBlocks_one]; exact Reach.nil
  | @step N M h i j hij s h0 h1 ih =>
    have := ih.step (Sum.inl i) (Sum.inl j) (by simpa using hij) s h0 h1
    convert this using 1
    ext x y
    rw [tmat_mul _ _ (by simpa using hij)]
    rcases x with x | x <;> rcases y with y | y <;> simp [tmat_mul i j hij]

theorem reach_inr {N : ℕ} {B : Matrix β β ℝ} (h : Reach N B) :
    Reach N (Matrix.fromBlocks (1 : Matrix α α ℝ) 0 0 B) := by
  induction h with
  | nil => rw [Matrix.fromBlocks_one]; exact Reach.nil
  | @step N M h i j hij s h0 h1 ih =>
    have := ih.step (Sum.inr i) (Sum.inr j) (by simpa using hij) s h0 h1
    convert this using 1
    ext x y
    rw [tmat_mul _ _ (by simpa using hij)]
    rcases x with x | x <;> rcases y with y | y <;> simp [tmat_mul i j hij]

theorem reach_equiv (e : α ≃ β) {N : ℕ} {A : Matrix α α ℝ} (h : Reach N A) :
    Reach N (A.submatrix e.symm e.symm) := by
  induction h with
  | nil => rw [Matrix.submatrix_one_equiv]; exact Reach.nil
  | @step N M h i j hij s h0 h1 ih =>
    have hij' : e i ≠ e j := fun h => hij (e.injective h)
    have h2 := ih.step (e i) (e j) hij' s h0 h1
    have e1 : (tmat i j s * M).submatrix e.symm e.symm
        = tmat (e i) (e j) s * M.submatrix e.symm e.symm := by
      ext x y
      rw [tmat_mul _ _ hij', Matrix.submatrix_apply, tmat_mul _ _ hij]
      simp [Equiv.symm_apply_eq]
    rw [e1]; exact h2

/-- `Tight n N`: some schedule of length `N` on `n` coordinates attains `f_n(N)`. -/
def Tight (n N : ℕ) : Prop := ∃ M : Matrix (Fin n) (Fin n) ℝ, Reach N M ∧ sq M = f n N

theorem tight_of {n N : ℕ} (hc : Fintype.card α = n) (A : Matrix α α ℝ) (h : Reach N A)
    (hs : sq A = f n N) : Tight n N := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hc
  refine ⟨_, reach_equiv e h, ?_⟩
  rw [← hs]
  unfold sq
  exact Fintype.sum_equiv e.symm _ _ fun x => Fintype.sum_equiv e.symm _ _ fun y => rfl

theorem tight_add {n m N N' : ℕ} (h : Tight n N) (h' : Tight m N')
    (hf : f n N + f m N' = f (n + m) (N + N')) : Tight (n + m) (N + N') := by
  obtain ⟨A, hA, hs⟩ := h
  obtain ⟨B, hB, hs'⟩ := h'
  have h1 := (reach_inl (β := Fin m) hA).mul (reach_inr (α := Fin n) hB)
  rw [Matrix.fromBlocks_multiply] at h1
  simp only [mul_one, one_mul, Matrix.mul_zero, add_zero, zero_add] at h1
  refine tight_of (by simp) _ h1 ?_
  rw [← hf, ← hs, ← hs']
  simp [sq, Fintype.sum_sum_type]

theorem tight_even {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (N : ℕ) (hN : N ≤ n / 2 * Nat.log 2 n) :
    Tight n N := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨M, hM, hs⟩ := optimal_even h2 N hN
  exact tight_of (ZMod.card n) M hM hs

theorem f_low {n N : ℕ} (hn : 0 < n) (h : 2 * N ≤ n) : f n N = (n : ℝ) - N := by
  unfold f
  rcases Nat.lt_or_ge (2 * N) n with hl | hl
  · rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]; push_cast; ring
  · have e : 2 * N = n := le_antisymm h hl
    have e' : (n : ℝ) = 2 * N := by exact_mod_cast e.symm
    rw [e, Nat.div_self hn, Nat.mod_self, e']; push_cast; ring

theorem f_mid {n N : ℕ} (hn : 0 < n) (h : n ≤ 2 * N) (h' : 2 * N ≤ 2 * n) :
    f n N = (3 * (n : ℝ) - 2 * N) / 4 := by
  unfold f
  rcases Nat.lt_or_ge (2 * N) (2 * n) with hl | hl
  · have e : 2 * N = (2 * N - n) + n * 1 := by omega
    have e1 : 2 * N / n = 1 := by
      rw [e, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega)]
    have e2 : 2 * N % n = 2 * N - n := by
      nth_rewrite 1 [e]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2, Nat.cast_sub h]; push_cast; ring
  · have e : N = n := by omega
    rw [e, Nat.mul_div_cancel _ hn, Nat.mul_mod_left]; push_cast; ring

theorem f_three {n N : ℕ} (hn : 0 < n) (h : 2 * N = 3 * n) : f n N = (n : ℝ) / 8 := by
  unfold f
  rw [h, Nat.mul_div_cancel _ hn, Nat.mul_mod_left]; norm_num

theorem f_three_odd {n N : ℕ} (hn : 3 < n) (h : 2 * N + 3 = 3 * n) :
    f n N = ((n : ℝ) + 3) / 8 := by
  have e : 2 * N = (n - 3) + n * 2 := by omega
  unfold f
  rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.cast_sub hn.le]
  push_cast; ring

set_option maxRecDepth 100000 in
theorem tight5 (N : ℕ) (hN : N ≤ 4) : Tight 5 N := by
  unfold Tight
  interval_cases N
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 5) []
      (by decide) 5 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 5) [(2, 3)]
      (by decide) 16 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 5) [(1, 4), (2, 3)]
      (by decide) 48 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 5) [(0, 1), (1, 4), (2, 3)]
      (by decide) 144 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 5) [(2, 4), (0, 1), (1, 4), (2, 3)]
      (by decide) 448 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩

set_option maxRecDepth 100000 in
theorem tight7 (N : ℕ) (hN : N ≤ 6) : Tight 7 N := by
  unfold Tight
  interval_cases N
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 7) []
      (by decide) 7 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 7) [(1, 6)]
      (by decide) 24 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 7) [(0, 2), (1, 6)]
      (by decide) 80 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 7) [(4, 5), (0, 2), (1, 6)]
      (by decide) 256 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 7) [(0, 3), (4, 5), (0, 2), (1, 6)]
      (by decide) 832 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 7) [(2, 6), (0, 3), (4, 5), (0, 2), (1, 6)]
      (by decide) 2816 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩
  · obtain ⟨M, hM, hs⟩ := sq_z (m := 7) [(1, 5), (2, 6), (0, 3), (4, 5), (0, 2), (1, 6)]
      (by decide) 9216 (by decide +kernel)
    exact ⟨M, hM, by rw [hs]; norm_num [f]⟩

/-- Proposition 4.1(a). -/
theorem tight_odd_low {n : ℕ} (ho : Odd n) (h5 : 5 ≤ n) (N : ℕ) (hN : N ≤ n - 1) : Tight n N := by
  obtain ⟨m, hm⟩ := ho
  rcases Nat.lt_or_ge n 9 with hl | hl
  · have : n = 5 ∨ n = 7 := by omega
    rcases this with rfl | rfl
    · exact tight5 N (by omega)
    · exact tight7 N (by omega)
  · obtain ⟨e, he⟩ : ∃ e, n = 5 + e := ⟨n - 5, by omega⟩
    subst he
    have h2 : 2 ∣ e := by omega
    have he4 : 4 ≤ e := by omega
    have hlog : 2 ≤ Nat.log 2 e := Nat.le_log_of_pow_le (by norm_num) (by simpa using he4)
    have hT : ∀ N', N' ≤ e → Tight e N' := fun N' h' => tight_even (by omega) h2 N' (by
      have := Nat.mul_le_mul_left (e / 2) hlog
      omega)
    have key : ∀ a N', a ≤ 4 → N' ≤ e → N = a + N' →
        f 5 a + f e N' = f (5 + e) N → Tight (5 + e) N := by
      intro a N' ha hN' hN hf
      rw [hN] at hf ⊢
      exact tight_add (tight5 a ha) (hT N' hN') hf
    rcases Nat.lt_or_ge N 3 with h | h
    · refine key 0 N (by omega) (by omega) (by omega) ?_
      rw [f_low (by omega) (by omega), f_low (by omega) (by omega), f_low (by omega) (by omega)]
      push_cast; ring
    rcases Nat.lt_or_ge (2 * N) (5 + e) with h' | h'
    · refine key 2 (N - 2) (by omega) (by omega) (by omega) ?_
      rw [f_low (by omega) (by omega), f_low (by omega) (by omega), f_low (by omega) (by omega),
        Nat.cast_sub (by omega)]
      push_cast; ring
    rcases Nat.lt_or_ge N (4 + e) with h'' | h''
    · refine key 3 (N - 3) (by omega) (by omega) (by omega) ?_
      rw [f_mid (by omega) (by omega) (by omega), f_mid (by omega) (by omega) (by omega),
        f_mid (by omega) (by omega) (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    · refine key 4 (N - 4) (by omega) (by omega) (by omega) ?_
      rw [f_mid (by omega) (by omega) (by omega), f_mid (by omega) (by omega) (by omega),
        f_mid (by omega) (by omega) (by omega), Nat.cast_sub (by omega)]
      push_cast; ring

/-- Proposition 4.1(b): `N = 3(n-1)/2` for all odd `n ≥ 7`. -/
theorem tight_odd_three {n : ℕ} (ho : Odd n) (h7 : 7 ≤ n) : Tight n (3 * ((n - 1) / 2)) := by
  obtain ⟨m, hm⟩ := ho
  rcases Nat.lt_or_ge n 15 with hl | hl
  · have : n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact tight_7
    · exact tight_9
    · exact tight_11
    · exact tight_13
  · obtain ⟨e, he⟩ : ∃ e, n = 7 + e := ⟨n - 7, by omega⟩
    subst he
    have h2 : 2 ∣ e := by omega
    have hlog : 3 ≤ Nat.log 2 e := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
    have hT : Tight e (3 * (e / 2)) := tight_even (by omega) h2 _ (by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hlog)
    have hN : 3 * ((7 + e - 1) / 2) = 9 + 3 * (e / 2) := by omega
    rw [hN]
    refine tight_add tight_7 hT ?_
    rw [f_three_odd (n := 7) (N := 9) (by omega) (by omega), f_three (by omega) (by omega),
      f_three_odd (by omega) (by omega)]
    push_cast; ring

end Blocks

end FixedSchedule

#print axioms FixedSchedule.Reach.err_eq
#print axioms FixedSchedule.levels
#print axioms FixedSchedule.lower_bound_err
#print axioms FixedSchedule.f_ge_rpow
#print axioms FixedSchedule.exact_count
#print axioms FixedSchedule.count_ge_log
#print axioms FixedSchedule.count_gt_log
#print axioms FixedSchedule.count_eq_log
#print axioms FixedSchedule.jjl_lower
#print axioms FixedSchedule.reach_K
#print axioms FixedSchedule.K_entry
#print axioms FixedSchedule.cnt_sq
#print axioms FixedSchedule.err_even
#print axioms FixedSchedule.err_odd
#print axioms FixedSchedule.err_even_le
#print axioms FixedSchedule.err_odd_le
#print axioms FixedSchedule.err_even_clog
#print axioms FixedSchedule.reach_part
#print axioms FixedSchedule.sq_part
#print axioms FixedSchedule.minimum_even
#print axioms FixedSchedule.gap_odd
#print axioms FixedSchedule.rounds_bound
#print axioms FixedSchedule.mean_square
#print axioms FixedSchedule.adaptive
#print axioms FixedSchedule.one_sided
#print axioms FixedSchedule.three_steps
#print axioms FixedSchedule.tight_7
#print axioms FixedSchedule.tight_9
#print axioms FixedSchedule.tight_11
#print axioms FixedSchedule.tight_13
#print axioms FixedSchedule.tight_6
#print axioms FixedSchedule.tight_odd_low
#print axioms FixedSchedule.tight_odd_three
