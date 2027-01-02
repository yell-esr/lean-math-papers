/-
  IdempotentSums.lean -- companion to
  "Norms of sums of mutually annihilating idempotents in Hilbert space, and almost Auerbach systems"
  Lean 4 + Mathlib (toolchain leanprover/lean4:v4.37.0-rc2).

  STATUS: run by the user on their own computer with Lean 4 and Mathlib (toolchain leanprover/lean4:v4.37.0-rc2); it passed.
  Compiled in the cloud, no `sorry`; the axioms are printed at the end of the file.

  Correspondence with the paper (`rho` is ρ, `Sᶜ` the complement of `S`):
    Lemma 2.1 (perfect square)         key
    Theorem 1.1                        norm_add_le_sub_one
    Corollary 1.2                      IsFamily.norm_sum_le, IsSystem.norm_sum_le_min
    Lemma 2.2                          norm_compl
    Theorem 1.3                        range_iff (range_nec in every Hilbert space, range_suff), range_nonempty
    Eq. (1.2)                          rho_add_inv
    Lemma 2.3                          norm_refl_le
    Proposition 2.4                    distortion
    Theorem 1.4 (a)                    IsSystem.norm_mult_le' ; attained: complex_sharp, complex_sharp'
    Theorem 1.4 (b)                    IsSystem.norm_real_mult_le ; attained: real_best
    Corollary 1.5                      uniform_le, uniform_sharp_real, uniform_sharp_complex
    Lemma 3.1                          block, block_system, block_sign
    Lemma 3.2                          polygon
    Corollary 1.6 (a)-(d)              auerbach_distortion, auerbach_mult, auerbach_sets, auerbach_sharp
    Proposition 5.1                    four (with orth_of_norm_le_one)
    Section 5.2                        banach_example
  Not contained: infinite index sets beyond finite partial sums (the operator T of Eq. (1.3) and its
  optimality), the deduction of Theorem 1.1 from Fiedler's theorem, the remarks on k <= 3 and on the
  function φ in Section 5.1, statements quoted from the literature.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SumIdem
open Finset

theorem sqle {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (abs_le_of_sq_le_sq' h hb).2

section general
variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-! ## 1. Two idempotents -/

/-- The norm of a real combination of three vectors. -/
theorem norm_sq_comb (a b c : ℝ) (x y z : H) :
    ‖(a : 𝕜) • x + (b : 𝕜) • y + (c : 𝕜) • z‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + c ^ 2 * ‖z‖ ^ 2
      + 2 * a * b * RCLike.re ⟪x, y⟫ + 2 * a * c * RCLike.re ⟪x, z⟫ + 2 * b * c * RCLike.re ⟪y, z⟫ := by
  rw [norm_add_sq (𝕜 := 𝕜), norm_add_sq (𝕜 := 𝕜)]
  simp only [norm_smul, inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
    map_add, RCLike.re_ofReal_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
  ring

theorem one_le_norm {P : H →L[𝕜] H} (hP : P * P = P) (h0 : P ≠ 0) : 1 ≤ ‖P‖ := by
  have h1 : ‖P‖ ≤ ‖P‖ * ‖P‖ := by
    calc ‖P‖ = ‖P * P‖ := by rw [hP]
      _ ≤ _ := norm_mul_le _ _
  have h2 : 0 < ‖P‖ := norm_pos_iff.mpr h0
  by_contra h
  push Not at h
  nlinarith

theorem app_idem {P : H →L[𝕜] H} (hP : P * P = P) (x : H) : P (P x) = P x := by
  have := congrArg (fun T : H →L[𝕜] H => T x) hP
  simpa using this

/-- Lemma 2.1 (the perfect square). -/
theorem key {P : H →L[𝕜] H} (hP : P * P = P) (h0 : P ≠ 0) {e n : H} {s t : ℝ}
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hs : 0 ≤ s) (hts : t ^ 2 = s ^ 2 + 2 * s)
    (hen : ⟪e, n⟫ = 0) (hzn : ⟪P e, n⟫ = 0) (hPn : P n = ((-t : ℝ) : 𝕜) • P e) :
    1 + RCLike.re ⟪P e, e⟫ * s ≤ ‖P‖ := by
  have h1 := one_le_norm hP h0
  set z := P e with hz
  set p := RCLike.re ⟪z, e⟫ with hp
  by_cases hz0 : z = 0
  · have : p = 0 := by rw [hp, hz0]; simp
    rw [this]; linarith
  have hy : 0 < ‖z‖ ^ 2 := by positivity
  set y2 := ‖z‖ ^ 2 with hy2
  by_cases hK : 1 + p * s ≤ 0
  · linarith
  push Not at hK
  set K := 1 + p * s with hKd
  set Y := y2 * (s ^ 2 + s) with hY
  have hY0 : 0 ≤ Y := by positivity
  set x : H := (K : 𝕜) • z + ((-(s * y2) : ℝ) : 𝕜) • e + ((-(t * y2) : ℝ) : 𝕜) • n with hx
  have hPz : P z = z := app_idem hP e
  have hPx : P x = ((K + Y : ℝ) : 𝕜) • z := by
    have hPn' : P n = ((-t : ℝ) : 𝕜) • z := hPn
    rw [hx, map_add, map_add, map_smul, map_smul, map_smul, hPz, ← hz, hPn', smul_smul, ← add_smul, ← add_smul]
    congr 1
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_add, ← RCLike.ofReal_add]
    congr 1
    rw [hY]
    linear_combination y2 * hts
  have hnx : ‖x‖ ^ 2 = y2 * (1 - p ^ 2 * s ^ 2 + 2 * Y) := by
    rw [hx, norm_sq_comb, hzn, hen, he, hn, ← hy2, ← hp]
    simp only [map_zero, mul_zero, add_zero, hY, hKd]
    linear_combination (y2 ^ 2) * hts
  have hle : ‖P x‖ ≤ ‖P‖ * ‖x‖ := P.le_opNorm x
  have hPxn : ‖P x‖ ^ 2 = (K + Y) ^ 2 * y2 := by
    rw [hPx, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have hsq : (K + Y) ^ 2 * y2 ≤ ‖P‖ ^ 2 * (y2 * (1 - p ^ 2 * s ^ 2 + 2 * Y)) := by
    rw [← hPxn, ← hnx, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h3 : (K + Y) ^ 2 ≤ ‖P‖ ^ 2 * (1 - p ^ 2 * s ^ 2 + 2 * Y) := by
    have : (K + Y) ^ 2 * y2 ≤ (‖P‖ ^ 2 * (1 - p ^ 2 * s ^ 2 + 2 * Y)) * y2 := by linarith
    exact le_of_mul_le_mul_right this hy
  have h4 : (K + Y) ^ 2 - K ^ 2 * (1 - p ^ 2 * s ^ 2 + 2 * Y) = (K * (p * s) - Y) ^ 2 := by
    rw [hKd]; ring
  have hX : 0 < 1 - p ^ 2 * s ^ 2 + 2 * Y := by
    have : 0 < (K + Y) ^ 2 := by positivity
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖P‖) h
    linarith
  have h5 : K ^ 2 ≤ ‖P‖ ^ 2 := by
    have : K ^ 2 * (1 - p ^ 2 * s ^ 2 + 2 * Y) ≤ ‖P‖ ^ 2 * (1 - p ^ 2 * s ^ 2 + 2 * Y) := by
      nlinarith [sq_nonneg (K * (p * s) - Y)]
    exact le_of_mul_le_mul_right this hX
  exact sqle h5 (norm_nonneg _)

theorem add_apply' {P Q : H →L[𝕜] H} {x : H} : (P + Q) x = P x + Q x := rfl

/-- Theorem 1.1. -/
theorem norm_add_le_sub_one [CompleteSpace H] {P Q : H →L[𝕜] H} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) :
    ‖P + Q‖ ≤ ‖P‖ + ‖Q‖ - 1 := by
  have h1 := one_le_norm hP hP0
  have h2 := one_le_norm hQ hQ0
  have aPQ : ∀ x, P (Q x) = 0 := fun x => by
    simpa using congrArg (fun T : H →L[𝕜] H => T x) hPQ
  have aQP : ∀ x, Q (P x) = 0 := fun x => by
    simpa using congrArg (fun T : H →L[𝕜] H => T x) hQP
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
  set R : H →L[𝕜] H := P + Q with hR
  set u := R x with hu
  set r := x - u with hr
  have Ru : R u = u := by
    simp only [hu, hR, add_apply', map_add, app_idem hP, app_idem hQ, aPQ, aQP, add_zero, zero_add]
  have Pr : P r = 0 := by
    simp only [hr, hu, hR, add_apply', map_sub, map_add, app_idem hP, aPQ, add_zero, sub_self]
  have Qr : Q r = 0 := by
    simp only [hr, hu, hR, add_apply', map_sub, map_add, app_idem hQ, aQP, zero_add, sub_self]
  let U : Submodule 𝕜 H := LinearMap.ker ((ContinuousLinearMap.id 𝕜 H - R : H →L[𝕜] H) : H →ₗ[𝕜] H)
  have memU : ∀ w, w ∈ U ↔ R w = w := fun w => by
    simp only [U, LinearMap.mem_ker]
    change w - R w = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  have clU : IsClosed (U : Set H) := by
    have : (U : Set H) = (ContinuousLinearMap.id 𝕜 H - R) ⁻¹' {0} := by
      ext w; simp [U]
    rw [this]
    exact isClosed_singleton.preimage (ContinuousLinearMap.continuous _)
  have : CompleteSpace U := clU.completeSpace_coe
  obtain ⟨g, hg, n, hn, hgn⟩ : ∃ g ∈ U, ∃ n ∈ Uᗮ, r = g + n :=
    Submodule.exists_add_mem_mem_orthogonal (K := U) r
  have on : ∀ w ∈ U, ⟪w, n⟫ = 0 := fun w hw => (Submodule.mem_orthogonal U n).mp hn w hw
  have Rg : R g = g := (memU g).mp hg
  have uU : u ∈ U := (memU u).mpr Ru
  have hxe : x = (u + g) + n := by rw [add_assoc, ← hgn, hr]; abel
  have hxn : ‖x‖ ^ 2 = ‖u + g‖ ^ 2 + ‖n‖ ^ 2 := by
    rw [hxe, norm_add_sq (𝕜 := 𝕜), on _ (U.add_mem uU hg)]; simp
  by_cases hg0 : g = 0
  · have : ‖u‖ ≤ ‖x‖ := by
      rw [hg0, add_zero] at hxn
      exact sqle (by nlinarith [sq_nonneg ‖n‖]) (norm_nonneg _)
    nlinarith [norm_nonneg x]
  have hn0 : n ≠ 0 := by
    intro h
    apply hg0
    have : R r = 0 := by simp [hR, add_apply', Pr, Qr]
    rw [hgn, h, add_zero, Rg] at this
    exact this
  have gp : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have np : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  set t := ‖g‖ / ‖n‖ with ht
  have tp : 0 < t := div_pos gp np
  set s := √(1 + t ^ 2) - 1 with hs
  have hsq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by
    have : 1 ≤ √(1 + t ^ 2) := by
      rw [Real.one_le_sqrt]; nlinarith
    linarith
  have hts : t ^ 2 = s ^ 2 + 2 * s := by rw [hs]; linear_combination -hsq
  set e : H := ((‖g‖⁻¹ : ℝ) : 𝕜) • g with he
  set m : H := ((‖n‖⁻¹ : ℝ) : 𝕜) • n with hm
  have ge : g = ((‖g‖ : ℝ) : 𝕜) • e := by
    rw [he, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ gp.ne']; simp
  have ne' : ‖e‖ = 1 := by
    rw [he, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr gp), inv_mul_cancel₀ gp.ne']
  have nm : ‖m‖ = 1 := by
    rw [hm, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr np), inv_mul_cancel₀ np.ne']
  have eU : e ∈ U := U.smul_mem _ hg
  have Re : R e = e := (memU e).mp eU
  have omU : ∀ w ∈ U, ⟪w, m⟫ = 0 := fun w hw => by rw [hm, inner_smul_right, on w hw, mul_zero]
  have gen : ∀ A : H →L[𝕜] H, A r = 0 → A m = ((-t : ℝ) : 𝕜) • A e := by
    intro A hA
    have hAn : A n = -(((‖g‖ : ℝ) : 𝕜) • A e) := by
      rw [← map_smul, ← ge]
      rw [hgn, map_add] at hA
      exact eq_neg_of_add_eq_zero_right hA
    rw [hm, map_smul, hAn, smul_neg, smul_smul, ← neg_smul,
      ← RCLike.ofReal_mul, ← RCLike.ofReal_neg, ht]
    congr 2
    field_simp
  have PU : ∀ w, P w ∈ U := fun w => (memU _).mpr (by
    simp only [hR, add_apply', app_idem hP, aQP, add_zero])
  have QU : ∀ w, Q w ∈ U := fun w => (memU _).mpr (by
    simp only [hR, add_apply', app_idem hQ, aPQ, zero_add])
  have k1 := key hP hP0 ne' nm hs0 hts (omU e eU) (omU _ (PU e)) (gen P Pr)
  have k2 := key hQ hQ0 ne' nm hs0 hts (omU e eU) (omU _ (QU e)) (gen Q Qr)
  have hsum : RCLike.re ⟪P e, e⟫ + RCLike.re ⟪Q e, e⟫ = 1 := by
    rw [← map_add, ← inner_add_left, ← add_apply', ← hR, Re, inner_self_eq_norm_sq_to_K, ne']; simp
  have hfin : ‖u‖ ≤ (1 + s) * ‖x‖ := by
    have hun : ‖u‖ ≤ ‖u + g‖ + ‖g‖ := by
      calc ‖u‖ = ‖(u + g) - g‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    have hg' : ‖g‖ = t * ‖n‖ := by rw [ht]; field_simp
    apply sqle _ (by positivity)
    rw [mul_pow, hxn]
    have e1 : (1 + s) ^ 2 = 1 + t ^ 2 := by rw [hts]; ring
    rw [e1]
    calc ‖u‖ ^ 2 ≤ (‖u + g‖ + t * ‖n‖) ^ 2 := by
          rw [← hg']; exact pow_le_pow_left₀ (norm_nonneg _) hun 2
      _ ≤ _ := by nlinarith [sq_nonneg (t * ‖u + g‖ - ‖n‖)]
  have hs2 : 1 + s ≤ ‖P‖ + ‖Q‖ - 1 := by nlinarith
  exact hfin.trans (mul_le_mul_of_nonneg_right hs2 (norm_nonneg _))
end general

section systems
variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {ι : Type*} [DecidableEq ι]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-! ## 2. Families -/

/-- Nonzero, mutually annihilating idempotents. -/
structure IsFamily (P : ι → H →L[𝕜] H) : Prop where
  ne : ∀ i, P i ≠ 0
  idem : ∀ i, P i * P i = P i
  ann : ∀ i j, i ≠ j → P i * P j = 0

theorem IsFamily.sum_mul_sum {P : ι → H →L[𝕜] H} (h : IsFamily P) (S T : Finset ι) :
    (∑ i ∈ S, P i) * (∑ j ∈ T, P j) = ∑ i ∈ S ∩ T, P i := by
  rw [Finset.sum_mul_sum]
  have : ∀ i ∈ S, ∑ j ∈ T, P i * P j = if i ∈ T then P i else 0 := by
    intro i _
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi, Finset.sum_eq_single i, h.idem]
      · intro j _ hj; exact h.ann i j (Ne.symm hj)
      · intro h'; exact absurd hi h'
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun j hj => h.ann i j (fun e => hi (e ▸ hj))
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

theorem IsFamily.sum_idem {P : ι → H →L[𝕜] H} (h : IsFamily P) (S : Finset ι) :
    (∑ i ∈ S, P i) * (∑ j ∈ S, P j) = ∑ i ∈ S, P i := by
  rw [h.sum_mul_sum, Finset.inter_self]

theorem IsFamily.sum_ne {P : ι → H →L[𝕜] H} (h : IsFamily P) {S : Finset ι} (hS : S.Nonempty) :
    ∑ i ∈ S, P i ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  intro h0
  have h1 := h.sum_mul_sum {i} S
  rw [h0, mul_zero, Finset.singleton_inter_of_mem hi, Finset.sum_singleton] at h1
  exact h.ne i h1.symm

/-- Corollary 1.2, first inequality. -/
theorem IsFamily.norm_sum_le [CompleteSpace H] {P : ι → H →L[𝕜] H} (h : IsFamily P) {S : Finset ι}
    (hS : S.Nonempty) : ‖∑ i ∈ S, P i‖ ≤ 1 + ∑ i ∈ S, (‖P i‖ - 1) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a S ha hS ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have h1 := h.sum_mul_sum {a} S
    have h2 := h.sum_mul_sum S {a}
    rw [Finset.singleton_inter_of_notMem ha, Finset.sum_singleton, Finset.sum_empty] at h1
    rw [Finset.inter_singleton_of_notMem ha, Finset.sum_singleton, Finset.sum_empty] at h2
    have := norm_add_le_sub_one (h.idem a) (h.sum_idem S) h1 h2 (h.ne a) (h.sum_ne hS)
    linarith

/-- `‖P‖ ≤ ‖1 - P‖` for an idempotent `P ≠ 1`. -/
theorem norm_le_compl {P : H →L[𝕜] H} (hP : P * P = P) (h1 : P ≠ 1) : ‖P‖ ≤ ‖1 - P‖ := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, sub_mul, sub_mul, hP]; simp
  have hQ1 : 1 ≤ ‖1 - P‖ := one_le_norm hQ (sub_ne_zero.mpr (Ne.symm h1))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  set u := P x with hu
  set r := x - u with hr
  have Pu : P u = u := app_idem hP x
  have Pr : P r = 0 := by rw [hr, map_sub, Pu, ← hu, sub_self]
  have hx : x = u + r := by rw [hr]; abel
  by_cases hr0 : r = 0
  · have : x = u := by rw [hx, hr0, add_zero]
    rw [← this]
    nlinarith [norm_nonneg x]
  by_cases hu0 : u = 0
  · rw [hu0, norm_zero]; positivity
  have up : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have rp : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  set a := ‖r‖ / ‖u‖ with ha
  have ap : 0 < a := div_pos rp up
  set y : H := (a : 𝕜) • u + ((a⁻¹ : ℝ) : 𝕜) • r + ((0 : ℝ) : 𝕜) • (0 : H) with hy
  have hyn : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    have hx' : x = ((1 : ℝ) : 𝕜) • u + ((1 : ℝ) : 𝕜) • r + ((0 : ℝ) : 𝕜) • (0 : H) := by
      rw [hx]; simp
    rw [hx', hy, norm_sq_comb, norm_sq_comb]
    have h1 : a ^ 2 * ‖u‖ ^ 2 = ‖r‖ ^ 2 := by rw [ha]; field_simp
    have h2 : a⁻¹ ^ 2 * ‖r‖ ^ 2 = ‖u‖ ^ 2 := by rw [ha]; field_simp
    have h3 : a * a⁻¹ = 1 := mul_inv_cancel₀ ap.ne'
    rw [h1, h2]
    linear_combination (2 * RCLike.re ⟪u, r⟫) * h3
  have hy2 : ‖y‖ = ‖x‖ := by
    rw [← abs_of_nonneg (norm_nonneg y), ← abs_of_nonneg (norm_nonneg x)]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hyn
  have hQy : (1 - P) y = ((a⁻¹ : ℝ) : 𝕜) • r := by
    have : (1 - P) y = y - P y := rfl
    rw [this, hy]
    simp [map_add, map_smul, Pu, Pr]
  have hn : ‖(1 - P) y‖ = ‖u‖ := by
    rw [hQy, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr ap), ha]; field_simp
  calc ‖u‖ = ‖(1 - P) y‖ := hn.symm
    _ ≤ ‖1 - P‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [hy2]

/-- Lemma 2.2: `‖1 - P‖ = ‖P‖` for a nontrivial idempotent. -/
theorem norm_compl {P : H →L[𝕜] H} (hP : P * P = P) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    ‖1 - P‖ = ‖P‖ := by
  apply le_antisymm _ (norm_le_compl hP h1)
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, sub_mul, sub_mul, hP]; simp
  have := norm_le_compl hQ (by intro h; apply h0; simpa using h)
  simpa using this

/-- Families with sum `1`. -/
structure IsSystem [Fintype ι] (P : ι → H →L[𝕜] H) : Prop extends IsFamily P where
  sum_one : ∑ i, P i = 1

variable [Fintype ι]

theorem IsSystem.compl {P : ι → H →L[𝕜] H} (h : IsSystem P) (S : Finset ι) :
    ∑ i ∈ Sᶜ, P i = 1 - ∑ i ∈ S, P i := by
  rw [← h.sum_one, ← Finset.sum_add_sum_compl S]; simp

theorem IsSystem.sum_ne_one {P : ι → H →L[𝕜] H} (h : IsSystem P) {S : Finset ι}
    (hS : Sᶜ.Nonempty) : ∑ i ∈ S, P i ≠ 1 := by
  intro h1
  have := h.compl S
  rw [h1, sub_self] at this
  exact h.sum_ne hS this

theorem IsSystem.norm_compl {P : ι → H →L[𝕜] H} (h : IsSystem P) {S : Finset ι}
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) : ‖∑ i ∈ Sᶜ, P i‖ = ‖∑ i ∈ S, P i‖ := by
  rw [h.compl, SumIdem.norm_compl (h.sum_idem S) (h.sum_ne hS) (h.sum_ne_one hS')]

/-- Corollary 1.2: the bound by the smaller side. -/
theorem IsSystem.norm_sum_le_min [CompleteSpace H] {P : ι → H →L[𝕜] H} (h : IsSystem P)
    {S : Finset ι} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    ‖∑ i ∈ S, P i‖ ≤ 1 + min (∑ i ∈ S, (‖P i‖ - 1)) (∑ i ∈ Sᶜ, (‖P i‖ - 1)) := by
  have h1 := h.norm_sum_le hS
  have h2 := h.norm_sum_le hS'
  rw [h.norm_compl hS hS'] at h2
  rcases min_choice (∑ i ∈ S, (‖P i‖ - 1)) (∑ i ∈ Sᶜ, (‖P i‖ - 1)) with h | h <;> rw [h] <;> assumption

/-- Necessity in Theorem 1.3: one member against the rest. -/
theorem IsSystem.norm_le_add [CompleteSpace H] {P : ι → H →L[𝕜] H} (h : IsSystem P)
    {S : Finset ι} (hS' : Sᶜ.Nonempty) {i : ι} (hi : i ∈ S) :
    ‖P i‖ - 1 ≤ (‖∑ j ∈ S, P j‖ - 1) + ∑ j ∈ S.erase i, (‖P j‖ - 1) := by
  have hSne : S.Nonempty := ⟨i, hi⟩
  by_cases he : (S.erase i).Nonempty
  · have h3 := h.norm_sum_le he
    have e1 : (∑ j ∈ Sᶜ, P j) * (∑ j ∈ S.erase i, P j) = 0 := by
      rw [h.sum_mul_sum]
      have : Sᶜ ∩ S.erase i = ∅ := by ext x; simp; tauto
      rw [this, Finset.sum_empty]
    have e2 : (∑ j ∈ S.erase i, P j) * (∑ j ∈ Sᶜ, P j) = 0 := by
      rw [h.sum_mul_sum]
      have : S.erase i ∩ Sᶜ = ∅ := by ext x; simp
      rw [this, Finset.sum_empty]
    have h4 := norm_add_le_sub_one (h.sum_idem _) (h.sum_idem _) e1 e2 (h.sum_ne hS') (h.sum_ne he)
    have e3 : (∑ j ∈ Sᶜ, P j) + (∑ j ∈ S.erase i, P j) = 1 - P i := by
      rw [h.compl, ← Finset.add_sum_erase S P hi]; abel
    have e4 : P i ≠ 1 := by
      have := h.sum_ne_one (S := {i}) (by
        obtain ⟨x, hx⟩ := hS'
        exact ⟨x, by simp at hx ⊢; rintro rfl; exact hx hi⟩)
      simpa using this
    rw [e3, SumIdem.norm_compl (h.idem i) (h.ne i) e4, h.norm_compl hSne hS'] at h4
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [← Finset.add_sum_erase S P hi, he]; simp

/-! ## 3. Reflections -/

/-- `ρ(s) = 1 + s + √(s² + 2 s)`. -/
noncomputable def rho (s : ℝ) : ℝ := 1 + s + √(s ^ 2 + 2 * s)

theorem rho_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : rho s ≤ rho t := by
  unfold rho
  have : √(s ^ 2 + 2 * s) ≤ √(t ^ 2 + 2 * t) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

theorem rho_strict {s t : ℝ} (hs : 0 ≤ s) (h : s < t) : rho s < rho t := by
  unfold rho
  have : √(s ^ 2 + 2 * s) ≤ √(t ^ 2 + 2 * t) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

theorem one_le_rho {s : ℝ} (hs : 0 ≤ s) : 1 ≤ rho s := by
  unfold rho
  have := Real.sqrt_nonneg (s ^ 2 + 2 * s)
  linarith

theorem rho_zero : rho 0 = 1 := by simp [rho]

theorem rho_quad {s : ℝ} (hs : 0 ≤ s) : rho s ^ 2 + 1 = 2 * (1 + s) * rho s := by
  have := Real.sq_sqrt (show 0 ≤ s ^ 2 + 2 * s by positivity)
  unfold rho
  linear_combination this

/-- `ρ(s) + 1/ρ(s) = 2 + 2 s`. -/
theorem rho_add_inv {s : ℝ} (hs : 0 ≤ s) : rho s + (rho s)⁻¹ = 2 + 2 * s := by
  have h1 : 0 < rho s := lt_of_lt_of_le one_pos (one_le_rho hs)
  field_simp
  linear_combination rho_quad hs

theorem le_rho {s k : ℝ} (hs : 0 ≤ s) (h : k ^ 2 + 1 ≤ 2 * (1 + s) * k) : k ≤ rho s := by
  unfold rho
  have : |k - 1 - s| ≤ √(s ^ 2 + 2 * s) := Real.abs_le_sqrt (by nlinarith)
  have := (abs_le.mp this).2
  linarith

/-- Lemma 2.3: the norm of `2P - 1` is at most `ρ(‖P‖ - 1)`. -/
theorem norm_refl_le {P : H →L[𝕜] H} (hP : P * P = P) (h0 : P ≠ 0) :
    ‖P - (1 - P)‖ ≤ rho (‖P‖ - 1) := by
  have hM := one_le_norm hP h0
  set M := ‖P‖ with hMd
  have hs : 0 ≤ M - 1 := by linarith
  set q := √((M - 1) ^ 2 + 2 * (M - 1)) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = M ^ 2 - 1 := by
    rw [hq, Real.sq_sqrt (by positivity)]; ring
  have hr : rho (M - 1) = M + q := by unfold rho; rw [← hq]; ring
  rw [hr]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
  set u := P x with hu
  set r := x - u with hrd
  have Pu : P u = u := app_idem hP x
  have Pr : P r = 0 := by rw [hrd, map_sub, Pu, ← hu, sub_self]
  have hx : x = u + r := by rw [hrd]; abel
  have hval : (P - (1 - P)) x = u - r := rfl
  rw [hval]
  set c := RCLike.re ⟪u, r⟫ with hc
  have n1 : ‖u - r‖ ^ 2 = ‖u‖ ^ 2 + ‖r‖ ^ 2 - 2 * c := by rw [norm_sub_sq (𝕜 := 𝕜)]; ring
  have n2 : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖r‖ ^ 2 + 2 * c := by rw [hx, norm_add_sq (𝕜 := 𝕜)]; ring
  have hl : ∀ l : ℝ, ‖u‖ ^ 2 ≤ M ^ 2 * (‖u‖ ^ 2 + l ^ 2 * ‖r‖ ^ 2 + 2 * l * c) := by
    intro l
    have e1 : P (((1 : ℝ) : 𝕜) • u + (l : 𝕜) • r + ((0 : ℝ) : 𝕜) • (0 : H)) = u := by
      simp [map_add, map_smul, Pu, Pr]
    have e2 := P.le_opNorm (((1 : ℝ) : 𝕜) • u + (l : 𝕜) • r + ((0 : ℝ) : 𝕜) • (0 : H))
    rw [e1] at e2
    have e3 := pow_le_pow_left₀ (norm_nonneg _) e2 2
    rw [mul_pow, norm_sq_comb] at e3
    simpa using e3
  have hcs : (M * c) ^ 2 ≤ (q * (‖u‖ * ‖r‖)) ^ 2 := by
    by_cases hr0 : ‖r‖ = 0
    · have : r = 0 := norm_eq_zero.mp hr0
      have : c = 0 := by rw [hc, this]; simp
      rw [this]; simp; positivity
    have rp : 0 < ‖r‖ ^ 2 := by positivity
    have := hl (-c / ‖r‖ ^ 2)
    have e : ‖u‖ ^ 2 + (-c / ‖r‖ ^ 2) ^ 2 * ‖r‖ ^ 2 + 2 * (-c / ‖r‖ ^ 2) * c = ‖u‖ ^ 2 - c ^ 2 / ‖r‖ ^ 2 := by
      field_simp; ring
    rw [e] at this
    have h2 : ‖u‖ ^ 2 * ‖r‖ ^ 2 ≤ M ^ 2 * (‖u‖ ^ 2 * ‖r‖ ^ 2 - c ^ 2) := by
      calc ‖u‖ ^ 2 * ‖r‖ ^ 2 ≤ (M ^ 2 * (‖u‖ ^ 2 - c ^ 2 / ‖r‖ ^ 2)) * ‖r‖ ^ 2 :=
            mul_le_mul_of_nonneg_right this rp.le
        _ = _ := by field_simp
    rw [mul_pow, mul_pow, mul_pow, hq2]
    nlinarith
  have hc1 : -(M * c) ≤ q * (‖u‖ * ‖r‖) := by
    have := abs_le_of_sq_le_sq' hcs (by positivity)
    linarith [this.1]
  have h1 : (M - q) * (M + q) = 1 := by linear_combination -hq2
  have hMq : 0 < M + q := by linarith
  have h2 : (M - q) * ‖u - r‖ ^ 2 ≤ (M + q) * ‖x‖ ^ 2 := by
    rw [n1, n2]
    nlinarith [mul_nonneg hq0 (sq_nonneg (‖u‖ - ‖r‖))]
  have h3 : ‖u - r‖ ^ 2 ≤ ((M + q) * ‖x‖) ^ 2 := by
    calc ‖u - r‖ ^ 2 = (M + q) * ((M - q) * ‖u - r‖ ^ 2) := by linear_combination (-‖u - r‖ ^ 2) * h1
      _ ≤ (M + q) * ((M + q) * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hMq.le
      _ = _ := by ring
  exact sqle h3 (by positivity)

/-! ## 4. Multipliers -/

/-- If a positive semidefinite form `σ (a² ‖x‖² - ‖T x‖²)` vanishes at `f`, its polar form does. -/
theorem polar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (T : E →ₗ[𝕜] H) {a σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h : ∀ x, 0 ≤ σ * (a ^ 2 * ‖x‖ ^ 2 - ‖T x‖ ^ 2)) {f : E}
    (hf : ‖T f‖ ^ 2 = a ^ 2 * ‖f‖ ^ 2) (x : E) : ⟪T f, T x⟫ = ((a ^ 2 : ℝ) : 𝕜) * ⟪f, x⟫ := by
  set w : 𝕜 := ((a ^ 2 : ℝ) : 𝕜) * ⟪f, x⟫ - ⟪T f, T x⟫ with hw
  set N := σ * (a ^ 2 * ‖x‖ ^ 2 - ‖T x‖ ^ 2) with hN
  have hN0 : 0 ≤ N := h x
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have key : ∀ τ : ℝ, 0 ≤ -2 * τ * ‖w‖ ^ 2 + τ ^ 2 * ‖w‖ ^ 2 * N := by
    intro τ
    set μ : 𝕜 := ((-(σ * τ) : ℝ) : 𝕜) * (starRingEnd 𝕜) w with hμ
    have h1 := h (f + μ • x)
    have hμn : ‖μ‖ ^ 2 = τ ^ 2 * ‖w‖ ^ 2 := by
      rw [hμ, norm_mul, RCLike.norm_ofReal, RCLike.norm_conj, mul_pow, sq_abs]
      linear_combination (τ ^ 2 * ‖w‖ ^ 2) * hσ2
    have hre : RCLike.re (μ * w) = -(σ * τ) * ‖w‖ ^ 2 := by
      rw [hμ, mul_assoc, RCLike.re_ofReal_mul, RCLike.conj_mul]
      norm_cast
    have e1 : ‖f + μ • x‖ ^ 2 = ‖f‖ ^ 2 + 2 * RCLike.re (μ * ⟪f, x⟫) + ‖μ‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := 𝕜), inner_smul_right, norm_smul, mul_pow]
    have e2 : ‖T (f + μ • x)‖ ^ 2 = ‖T f‖ ^ 2 + 2 * RCLike.re (μ * ⟪T f, T x⟫) + ‖μ‖ ^ 2 * ‖T x‖ ^ 2 := by
      rw [map_add, map_smul, norm_add_sq (𝕜 := 𝕜), inner_smul_right, norm_smul, mul_pow]
    have e3 : RCLike.re (μ * w) = a ^ 2 * RCLike.re (μ * ⟪f, x⟫) - RCLike.re (μ * ⟪T f, T x⟫) := by
      rw [hw, mul_sub, map_sub, mul_left_comm, RCLike.re_ofReal_mul]
    rw [e1, e2, hf, hμn] at h1
    rw [hre] at e3
    have : σ * (a ^ 2 * (‖f‖ ^ 2 + 2 * RCLike.re (μ * ⟪f, x⟫) + τ ^ 2 * ‖w‖ ^ 2 * ‖x‖ ^ 2) -
        (a ^ 2 * ‖f‖ ^ 2 + 2 * RCLike.re (μ * ⟪T f, T x⟫) + τ ^ 2 * ‖w‖ ^ 2 * ‖T x‖ ^ 2))
        = -2 * τ * ‖w‖ ^ 2 + τ ^ 2 * ‖w‖ ^ 2 * N := by
      rw [hN]
      linear_combination (-2 * σ) * e3 - 2 * τ * ‖w‖ ^ 2 * hσ2
    linarith
  have hw0 : ‖w‖ ^ 2 = 0 := by
    have h1 := key (1 / (N + 1))
    have hp : 0 < N + 1 := by linarith
    have e : -2 * (1 / (N + 1)) * ‖w‖ ^ 2 + (1 / (N + 1)) ^ 2 * ‖w‖ ^ 2 * N
        = -(‖w‖ ^ 2 * ((N + 2) / (N + 1) ^ 2)) := by field_simp; ring
    rw [e] at h1
    have h2 : 0 < (N + 2) / (N + 1) ^ 2 := by positivity
    have h3 : 0 ≤ ‖w‖ ^ 2 := by positivity
    by_contra hne
    have : 0 < ‖w‖ ^ 2 := lt_of_le_of_ne h3 (Ne.symm hne)
    have := mul_pos this h2
    linarith
  have : w = 0 := by simpa using hw0
  rw [hw, sub_eq_zero] at this
  exact this.symm

/-- The synthesis map `a ↦ ∑ a j • v j`. -/
noncomputable def syn (v : ι → H) : EuclideanSpace 𝕜 ι →ₗ[𝕜] H where
  toFun a := ∑ j, a j • v j
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [mul_smul, Finset.smul_sum]

theorem syn_apply (v : ι → H) (a : EuclideanSpace 𝕜 ι) : syn v a = ∑ j, a j • v j := rfl

theorem syn_single (v : ι → H) (j : ι) : syn (𝕜 := 𝕜) v (EuclideanSpace.single j 1) = v j := by
  rw [syn_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem final_real {α β T0 δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 ≤ T0)
    (hδ : δ = (α - β + 1 / β - 1 / α) / 2)
    (h : 2 * δ * (α - β + 1 / β - 1 / α) - 2 * δ ^ 2 ≤ 2 * T0) : α ≤ rho (T0 / 2) * β := by
  have h1 : (α - β + 1 / β - 1 / α) ^ 2 ≤ 4 * T0 := by rw [hδ] at h; nlinarith
  have h2 : α - β + 1 / β - 1 / α = (α - β) * (1 + 1 / (α * β)) := by field_simp; ring
  rw [h2, mul_pow] at h1
  have hp : 0 < α * β := mul_pos hα hβ
  have h3 : 4 / (α * β) ≤ (1 + 1 / (α * β)) ^ 2 := by
    have : (1 + 1 / (α * β)) ^ 2 - 4 / (α * β) = (1 - 1 / (α * β)) ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg (1 - 1 / (α * β))]
  have h4 : (α - β) ^ 2 * (4 / (α * β)) ≤ 4 * T0 :=
    (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans h1
  have h5 : (α - β) ^ 2 ≤ T0 * (α * β) := by
    have : (α - β) ^ 2 = ((α - β) ^ 2 * (4 / (α * β))) * (α * β) / 4 := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_right h4 hp.le
    linarith
  have h6 : α / β ≤ rho (T0 / 2) := by
    apply le_rho (by linarith)
    have : (α / β) ^ 2 + 1 - 2 * (1 + T0 / 2) * (α / β) = ((α - β) ^ 2 - T0 * (α * β)) / β ^ 2 := by
      field_simp; ring
    have h7 : ((α - β) ^ 2 - T0 * (α * β)) / β ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  rwa [div_le_iff₀ hβ] at h6

/-- Theorem 2.4: if `‖v j‖² = c j` and `|a j|² ≤ c j ‖∑ a i v i‖²`, then the synthesis map is an
isomorphism with `‖T‖ ‖T⁻¹‖ ≤ ρ(½ ∑ (c j - 1))`. -/
theorem distortion {v : ι → H} {c : ι → ℝ} (hc : ∀ j, 1 ≤ c j) (hv : ∀ j, ‖v j‖ ^ 2 = c j)
    (hd : ∀ (a : EuclideanSpace 𝕜 ι) j, ‖a j‖ ^ 2 ≤ c j * ‖∑ i, a i • v i‖ ^ 2)
    (a b : EuclideanSpace 𝕜 ι) :
    ‖∑ i, a i • v i‖ * ‖b‖ ≤ rho ((∑ j, (c j - 1)) / 2) * ‖∑ i, b i • v i‖ * ‖a‖ := by
  have hT0 : 0 ≤ ∑ j, (c j - 1) := Finset.sum_nonneg fun j _ => by linarith [hc j]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  set T : EuclideanSpace 𝕜 ι →ₗ[𝕜] H := syn v with hT
  have hTa : ∀ x, ∑ i, x i • v i = T x := fun x => rfl
  simp only [hTa] at hd ⊢
  have hcont : Continuous fun x : EuclideanSpace 𝕜 ι => ‖T x‖ :=
    (LinearMap.continuous_of_finiteDimensional T).norm
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1).Nonempty := by
    obtain ⟨i⟩ := hι
    exact ⟨EuclideanSpace.single i 1, by simp⟩
  obtain ⟨f, hf, hfmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  obtain ⟨e, he, hemin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hf1 : ‖f‖ = 1 := by simpa using hf
  have he1 : ‖e‖ = 1 := by simpa using he
  set α := ‖T f‖ with hα
  set β := ‖T e‖ with hβ
  have hnorm : ∀ x : EuclideanSpace 𝕜 ι, x ≠ 0 → ‖(((‖x‖⁻¹ : ℝ) : 𝕜) • x)‖ = 1 := fun x hx => by
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr this), inv_mul_cancel₀ this.ne']
  have hscale : ∀ x : EuclideanSpace 𝕜 ι, x ≠ 0 →
      ‖T (((‖x‖⁻¹ : ℝ) : 𝕜) • x)‖ = ‖x‖⁻¹ * ‖T x‖ := fun x hx => by
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr this)]
  have hup : ∀ x, ‖T x‖ ≤ α * ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    have h1 : ‖T (((‖x‖⁻¹ : ℝ) : 𝕜) • x)‖ ≤ α := hfmax (by simpa using hnorm x hx)
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [hscale x hx, inv_mul_le_iff₀ hp] at h1
    linarith
  have hlo : ∀ x, β * ‖x‖ ≤ ‖T x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    have h1 : β ≤ ‖T (((‖x‖⁻¹ : ℝ) : 𝕜) • x)‖ := hemin (by simpa using hnorm x hx)
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [hscale x hx, le_inv_mul_iff₀ hp] at h1
    linarith
  have hβ0 : 0 < β := by
    rw [hβ, norm_pos_iff]
    intro h0
    have : e = 0 := by
      ext j
      have := hd e j
      rw [h0] at this
      simp at this
      simpa using this
    rw [this] at he1; simp at he1
  have hαβ : β ≤ α := by have := hlo f; rw [hf1, mul_one] at this; exact this
  have hα0 : 0 < α := lt_of_lt_of_le hβ0 hαβ
  have main : α ≤ rho ((∑ j, (c j - 1)) / 2) * β := by
    by_cases hab : α = β
    · rw [hab]
      nlinarith [one_le_rho (show 0 ≤ (∑ j, (c j - 1)) / 2 by linarith)]
    have pf : ∀ x, ⟪T f, T x⟫ = ((α ^ 2 : ℝ) : 𝕜) * ⟪f, x⟫ := polar T (σ := 1) (Or.inl rfl)
      (fun x => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hup x) 2
        rw [mul_pow] at this; linarith) (by rw [hf1]; ring)
    have pe : ∀ x, ⟪T e, T x⟫ = ((β ^ 2 : ℝ) : 𝕜) * ⟪e, x⟫ := polar T (σ := -1) (Or.inr rfl)
      (fun x => by
        have := pow_le_pow_left₀ (by positivity) (hlo x) 2
        rw [mul_pow] at this; linarith) (by rw [he1]; ring)
    have hfe : ⟪f, e⟫ = 0 := by
      have h1 := pf e
      have h2 : ⟪T f, T e⟫ = ((β ^ 2 : ℝ) : 𝕜) * ⟪f, e⟫ := by
        rw [← inner_conj_symm, pe f, map_mul, RCLike.conj_ofReal, inner_conj_symm]
      rw [h1] at h2
      have h3 : (((α ^ 2 : ℝ) : 𝕜) - ((β ^ 2 : ℝ) : 𝕜)) * ⟪f, e⟫ = 0 := by rw [sub_mul, h2, sub_self]
      rcases mul_eq_zero.mp h3 with h | h
      · exfalso; apply hab
        rw [← RCLike.ofReal_sub, RCLike.ofReal_eq_zero] at h
        have : (α - β) * (α + β) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h | h <;> linarith
      · exact h
    have hTfe : ⟪T f, T e⟫ = 0 := by rw [pf, hfe, mul_zero]
    set δ := (α - β + 1 / β - 1 / α) / 2 with hδ
    have per : ∀ j, 2 * δ * (α * ‖f j‖ ^ 2 - β * ‖e j‖ ^ 2 + ‖e j‖ ^ 2 / β - ‖f j‖ ^ 2 / α)
        - δ ^ 2 * (‖f j‖ ^ 2 + ‖e j‖ ^ 2) ≤ 2 * (c j - 1) := by
      intro j
      set A : 𝕜 := ((-(δ / α) : ℝ) : 𝕜) * (starRingEnd 𝕜) (f j) with hA
      set B : 𝕜 := ((δ / β : ℝ) : 𝕜) * (starRingEnd 𝕜) (e j) with hB
      set x : EuclideanSpace 𝕜 ι := EuclideanSpace.single j 1 + (A • f + B • e) with hx
      have hxj : RCLike.re (x j) = 1 - δ / α * ‖f j‖ ^ 2 + δ / β * ‖e j‖ ^ 2 := by
        have : x j = 1 + (A * f j + B * e j) := by simp [hx]
        rw [this, hA, hB, mul_assoc, mul_assoc, RCLike.conj_mul, RCLike.conj_mul, map_add, map_add,
          RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, RCLike.one_re]
        norm_cast
        ring
      have hTs : T (EuclideanSpace.single j 1) = v j := syn_single v j
      have hvf : ⟪v j, T f⟫ = ((α ^ 2 : ℝ) : 𝕜) * f j := by
        rw [← hTs, ← inner_conj_symm, pf, map_mul, RCLike.conj_ofReal, inner_conj_symm]
        simp [EuclideanSpace.inner_single_left]
      have hve : ⟪v j, T e⟫ = ((β ^ 2 : ℝ) : 𝕜) * e j := by
        rw [← hTs, ← inner_conj_symm, pe, map_mul, RCLike.conj_ofReal, inner_conj_symm]
        simp [EuclideanSpace.inner_single_left]
      have hAn : ‖A‖ ^ 2 = (δ / α) ^ 2 * ‖f j‖ ^ 2 := by
        rw [hA, norm_mul, RCLike.norm_ofReal, RCLike.norm_conj, mul_pow, sq_abs]; ring
      have hBn : ‖B‖ ^ 2 = (δ / β) ^ 2 * ‖e j‖ ^ 2 := by
        rw [hB, norm_mul, RCLike.norm_ofReal, RCLike.norm_conj, mul_pow, sq_abs]
      have hTx : ‖T x‖ ^ 2 = c j + δ ^ 2 * (‖f j‖ ^ 2 + ‖e j‖ ^ 2) - 2 * δ * α * ‖f j‖ ^ 2
          + 2 * δ * β * ‖e j‖ ^ 2 := by
        rw [hx, map_add, map_add, map_smul, map_smul, hTs, norm_add_sq (𝕜 := 𝕜), norm_add_sq (𝕜 := 𝕜),
          inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_left, hTfe,
          hvf, hve, norm_smul, norm_smul, mul_pow, mul_pow, hAn, hBn, hv, ← hα, ← hβ]
        have q1 : RCLike.re (A * (((α ^ 2 : ℝ) : 𝕜) * f j)) = -(δ * α) * ‖f j‖ ^ 2 := by
          have : A * (((α ^ 2 : ℝ) : 𝕜) * f j)
              = ((-(δ / α) * α ^ 2 : ℝ) : 𝕜) * ((starRingEnd 𝕜) (f j) * f j) := by
            rw [hA]; push_cast; ring
          rw [this, RCLike.conj_mul, RCLike.re_ofReal_mul]
          norm_cast
          field_simp
        have q2 : RCLike.re (B * (((β ^ 2 : ℝ) : 𝕜) * e j)) = (δ * β) * ‖e j‖ ^ 2 := by
          have : B * (((β ^ 2 : ℝ) : 𝕜) * e j)
              = ((δ / β * β ^ 2 : ℝ) : 𝕜) * ((starRingEnd 𝕜) (e j) * e j) := by
            rw [hB]; push_cast; ring
          rw [this, RCLike.conj_mul, RCLike.re_ofReal_mul]
          norm_cast
          field_simp
        rw [map_add, q1, q2]
        simp only [mul_zero, map_zero]
        field_simp
        ring
      have h1 : ‖x j‖ ^ 2 ≤ c j * ‖T x‖ ^ 2 := hd x j
      have h2 : RCLike.re (x j) ≤ ‖x j‖ := RCLike.re_le_norm _
      have hcp : 0 < c j := by linarith [hc j]
      have h3 : 2 * ‖x j‖ ≤ c j + ‖T x‖ ^ 2 := by
        have h4 : (2 * ‖x j‖) ^ 2 ≤ (c j + ‖T x‖ ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (c j - ‖T x‖ ^ 2)]
        exact sqle h4 (by positivity)
      rw [hTx] at h3
      have h5 := h2
      rw [hxj] at h5
      have e1 : δ / α * ‖f j‖ ^ 2 = δ * (‖f j‖ ^ 2 / α) := by ring
      have e2 : δ / β * ‖e j‖ ^ 2 = δ * (‖e j‖ ^ 2 / β) := by ring
      rw [e1, e2] at h5
      nlinarith
    have hs1 : ∑ j, ‖f j‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hf1]; norm_num
    have hs2 : ∑ j, ‖e j‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, he1]; norm_num
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => per j
    have hl : ∑ j, (2 * δ * (α * ‖f j‖ ^ 2 - β * ‖e j‖ ^ 2 + ‖e j‖ ^ 2 / β - ‖f j‖ ^ 2 / α)
        - δ ^ 2 * (‖f j‖ ^ 2 + ‖e j‖ ^ 2)) = 2 * δ * (α - β + 1 / β - 1 / α) - 2 * δ ^ 2 := by
      have : ∀ j, (2 * δ * (α * ‖f j‖ ^ 2 - β * ‖e j‖ ^ 2 + ‖e j‖ ^ 2 / β - ‖f j‖ ^ 2 / α)
          - δ ^ 2 * (‖f j‖ ^ 2 + ‖e j‖ ^ 2))
          = (2 * δ * (α - 1 / α) - δ ^ 2) * ‖f j‖ ^ 2 + (2 * δ * (1 / β - β) - δ ^ 2) * ‖e j‖ ^ 2 := by
        intro j; ring
      simp only [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1, hs2]; ring
    rw [hl, ← Finset.mul_sum] at hsum
    exact final_real hα0 hβ0 hT0 hδ hsum
  calc ‖T a‖ * ‖b‖ ≤ (α * ‖a‖) * ‖b‖ := mul_le_mul_of_nonneg_right (hup a) (norm_nonneg _)
    _ ≤ ((rho ((∑ j, (c j - 1)) / 2) * β) * ‖a‖) * ‖b‖ := by gcongr
    _ = rho ((∑ j, (c j - 1)) / 2) * (β * ‖b‖) * ‖a‖ := by ring
    _ ≤ _ := by
      have := hlo b
      have h1 := one_le_rho (show 0 ≤ (∑ j, (c j - 1)) / 2 by linarith)
      gcongr

/-- Theorem 1.4(a), basic form. -/
theorem IsSystem.norm_mult_le {P : ι → H →L[𝕜] H} (h : IsSystem P) {l : ι → 𝕜}
    (hl : ∀ i, ‖l i‖ ≤ 1) : ‖∑ i, l i • P i‖ ≤ rho ((∑ i, (‖P i‖ - 1)) / 2) := by
  have hc : ∀ i, 1 ≤ ‖P i‖ := fun i => one_le_norm (h.idem i) (h.ne i)
  have hT0 : 0 ≤ (∑ i, (‖P i‖ - 1)) / 2 := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sub_nonneg.mpr (hc i)
    linarith
  have h1r := one_le_rho hT0
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
  have hex : ∀ i, ∃ y : H, y ≠ 0 ∧ P i y = y ∧ P i x = ((‖P i x‖ / ‖y‖ : ℝ) : 𝕜) • y := by
    intro i
    by_cases hx : P i x = 0
    · obtain ⟨w, hw⟩ : ∃ w, P i w ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h.ne i (ContinuousLinearMap.ext hcon)
      exact ⟨P i w, hw, app_idem (h.idem i) w, by simp [hx]⟩
    · refine ⟨P i x, hx, app_idem (h.idem i) x, ?_⟩
      rw [div_self (norm_ne_zero_iff.mpr hx)]; simp
  choose y hy0 hyP hyx using hex
  have yp : ∀ i, 0 < ‖y i‖ := fun i => norm_pos_iff.mpr (hy0 i)
  have cp : ∀ i, 0 < ‖P i‖ := fun i => by linarith [hc i]
  have sp : ∀ i, 0 < √‖P i‖ := fun i => Real.sqrt_pos.mpr (cp i)
  have sq : ∀ i, √‖P i‖ ^ 2 = ‖P i‖ := fun i => Real.sq_sqrt (cp i).le
  set v : ι → H := fun i => ((√‖P i‖ / ‖y i‖ : ℝ) : 𝕜) • y i with hv
  have hvn : ∀ i, ‖v i‖ ^ 2 = ‖P i‖ := fun i => by
    simp only [hv]
    have := yp i
    rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs, div_pow, sq i]
    field_simp
  have hPv : ∀ i j, P j (v i) = if i = j then v j else 0 := fun i j => by
    split_ifs with hij
    · subst hij; simp only [hv, map_smul, hyP]
    · simp only [hv, map_smul]
      rw [← hyP i]
      have := congrArg (fun T : H →L[𝕜] H => T (y i)) (h.ann j i (Ne.symm hij))
      have h2 : P j (P i (y i)) = 0 := by simpa using this
      rw [h2, smul_zero]
  have hPs : ∀ (a : EuclideanSpace 𝕜 ι) j, P j (∑ i, a i • v i) = a j • v j := fun a j => by
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, hPv, ite_eq_left rfl]
    · intro i _ hij; rw [map_smul, hPv, ite_eq_right hij, smul_zero]
    · simp
  have hd : ∀ (a : EuclideanSpace 𝕜 ι) j, ‖a j‖ ^ 2 ≤ ‖P j‖ * ‖∑ i, a i • v i‖ ^ 2 := fun a j => by
    have h1 := (P j).le_opNorm (∑ i, a i • v i)
    rw [hPs] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_smul, mul_pow, mul_pow, hvn] at h2
    have : ‖a j‖ ^ 2 * ‖P j‖ ≤ (‖P j‖ * ‖∑ i, a i • v i‖ ^ 2) * ‖P j‖ := by linarith
    exact le_of_mul_le_mul_right this (cp j)
  set μ : ι → ℝ := fun i => ‖P i x‖ / √‖P i‖ with hμ
  have hxv : ∀ i, P i x = (μ i : 𝕜) • v i := fun i => by
    have e : μ i * (√‖P i‖ / ‖y i‖) = ‖P i x‖ / ‖y i‖ := by
      have := sp i; have := yp i
      simp only [hμ]; field_simp
    simp only [hv]
    rw [smul_smul, ← RCLike.ofReal_mul, e]
    exact hyx i
  let b : EuclideanSpace 𝕜 ι := WithLp.toLp 2 fun i => (μ i : 𝕜)
  let a : EuclideanSpace 𝕜 ι := WithLp.toLp 2 fun i => l i * (μ i : 𝕜)
  have hb : ∑ i, b i • v i = x := by
    have : ∀ i, b i • v i = P i x := fun i => (hxv i).symm
    simp only [this]
    have := congrArg (fun T : H →L[𝕜] H => T x) h.sum_one
    simpa using this
  have ha : ∑ i, a i • v i = (∑ i, l i • P i) x := by
    have : ∀ i, a i • v i = l i • P i x := fun i => by
      have e : a i • v i = (l i * (μ i : 𝕜)) • v i := rfl
      rw [e, hxv i, mul_smul]
    simp only [this]
    simp
  have hab : ‖a‖ ≤ ‖b‖ := by
    apply sqle _ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : ‖a i‖ = ‖l i‖ * ‖b i‖ := norm_mul _ _
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hl i)) 2
  have hD := distortion hc hvn hd a b
  rw [ha, hb] at hD
  by_cases hb0 : ‖b‖ = 0
  · have : b = 0 := norm_eq_zero.mp hb0
    have hx0 : x = 0 := by rw [← hb, this]; simp
    rw [hx0]; simp
  · have bp : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0)
    have h2 : ‖(∑ i, l i • P i) x‖ * ‖b‖ ≤ (rho ((∑ i, (‖P i‖ - 1)) / 2) * ‖x‖) * ‖b‖ :=
      hD.trans (mul_le_mul_of_nonneg_left hab (by positivity))
    exact le_of_mul_le_mul_right h2 bp

/-- Theorem 1.4(a), upper bound for `‖P i‖ ≤ 1 + t i`. -/
theorem IsSystem.norm_mult_le' [CompleteSpace H] {P : ι → H →L[𝕜] H} (h : IsSystem P) {t : ι → ℝ}
    (ht : ∀ i, ‖P i‖ ≤ 1 + t i) {l : ι → 𝕜} (hl : ∀ i, ‖l i‖ ≤ 1) {i₀ i₁ : ι} (h01 : i₁ ≠ i₀) :
    ‖∑ i, l i • P i‖ ≤ rho (min ((∑ i, t i) / 2) (∑ i ∈ univ.erase i₀, t i)) := by
  have hc : ∀ i, 1 ≤ ‖P i‖ := fun i => one_le_norm (h.idem i) (h.ne i)
  have hT0 : 0 ≤ (∑ i, (‖P i‖ - 1)) / 2 := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sub_nonneg.mpr (hc i)
    linarith
  refine (h.norm_mult_le hl).trans (rho_mono hT0 (le_min ?_ ?_))
  · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (show ‖P i‖ - 1 ≤ t i by linarith [ht i])
    linarith
  · have h1 := h.norm_le_add (S := {i₀}) ⟨i₁, by simpa using h01⟩ (Finset.mem_singleton_self i₀)
    have h2 : ‖P i₀‖ - 1 ≤ ∑ i ∈ univ.erase i₀, (‖P i‖ - 1) := by
      have h3 := h.norm_sum_le (S := univ.erase i₀) ⟨i₁, by simpa using h01⟩
      have h4 := h.norm_compl (S := {i₀}) ⟨i₀, by simp⟩ ⟨i₁, by simpa using h01⟩
      have h5 : ({i₀} : Finset ι)ᶜ = univ.erase i₀ := by ext; simp
      rw [h5, Finset.sum_singleton] at h4
      linarith
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ univ.erase i₀) => (show ‖P i‖ - 1 ≤ t i by linarith [ht i])
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i₀)]
    linarith

/-- Signs: reflections. -/
theorem IsSystem.norm_sign_le [CompleteSpace H] {P : ι → H →L[𝕜] H} (h : IsSystem P) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : ∀ S : Finset ι, min (∑ i ∈ S, (‖P i‖ - 1)) (∑ i ∈ Sᶜ, (‖P i‖ - 1)) ≤ d)
    (S : Finset ι) : ‖(∑ i ∈ S, P i) - ∑ i ∈ Sᶜ, P i‖ ≤ rho d := by
  have h1 := one_le_rho hd0
  have hone : ‖(1 : H →L[𝕜] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [h.compl]
  by_cases hS : S.Nonempty
  · by_cases hS' : Sᶜ.Nonempty
    · refine (norm_refl_le (h.sum_idem S) (h.sum_ne hS)).trans (rho_mono ?_ ?_)
      · have := one_le_norm (h.sum_idem S) (h.sum_ne hS); linarith
      · have := h.norm_sum_le_min hS hS'; linarith [hd S]
    · have : S = univ := by
        rw [Finset.not_nonempty_iff_eq_empty] at hS'; simpa using hS'
      rw [this, h.sum_one, sub_self, sub_zero]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS]; simp only [Finset.sum_empty, sub_zero, zero_sub, norm_neg]; linarith

/-- A norm bound for all signs gives the bound on the real cube. -/
theorem cube {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : ι → V) {M : ℝ}
    (hM : ∀ S : Finset ι, ‖(∑ i ∈ S, A i) - ∑ i ∈ Sᶜ, A i‖ ≤ M) (F : Finset ι) :
    ∀ l : ι → ℝ, (∀ i ∉ F, l i = 1 ∨ l i = -1) → (∀ i ∈ F, |l i| ≤ 1) → ‖∑ i, l i • A i‖ ≤ M := by
  induction F using Finset.induction_on with
  | empty =>
    intro l hl _
    have h := hM (univ.filter fun i => l i = 1)
    have e : ∑ i, l i • A i = (∑ i ∈ univ.filter (fun i => l i = 1), A i)
        - ∑ i ∈ (univ.filter fun i => l i = 1)ᶜ, A i := by
      rw [← Finset.sum_add_sum_compl (univ.filter fun i => l i = 1), sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2, one_smul]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : l i ≠ 1 := by simpa using hi
        rcases hl i (by simp) with h | h
        · exact absurd h hi'
        · rw [h, neg_one_smul]
    rw [e]; exact h
  | insert a F ha ih =>
    intro l hl hF
    have hla := abs_le.mp (hF a (Finset.mem_insert_self a F))
    have g : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ‖∑ i, Function.update l a σ i • A i‖ ≤ M := by
      intro σ hσ
      apply ih
      · intro i hi
        by_cases hia : i = a
        · subst hia; simpa using hσ
        · rw [Function.update_of_ne hia]; exact hl i (by simp [hia, hi])
      · intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [Function.update_of_ne hia]; exact hF i (Finset.mem_insert_of_mem hi)
    have e : ∀ σ : ℝ, ∑ i, Function.update l a σ i • A i = σ • A a + ∑ i ∈ univ.erase a, l i • A i := by
      intro σ
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ a), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have g1 := g 1 (Or.inl rfl)
    have g2 := g (-1) (Or.inr rfl)
    rw [e] at g1 g2
    have e3 : ∑ i, l i • A i = ((1 + l a) / 2) • ((1 : ℝ) • A a + ∑ i ∈ univ.erase a, l i • A i)
        + ((1 - l a) / 2) • ((-1 : ℝ) • A a + ∑ i ∈ univ.erase a, l i • A i) := by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ a), smul_add, smul_add, smul_smul, smul_smul,
        add_add_add_comm, ← add_smul, ← add_smul]
      congr 1
      · congr 1; ring
      · rw [show (1 + l a) / 2 + (1 - l a) / 2 = 1 by ring, one_smul]
    rw [e3]
    calc _ ≤ ‖((1 + l a) / 2) • ((1 : ℝ) • A a + ∑ i ∈ univ.erase a, l i • A i)‖
          + ‖((1 - l a) / 2) • ((-1 : ℝ) • A a + ∑ i ∈ univ.erase a, l i • A i)‖ := norm_add_le _ _
      _ ≤ ((1 + l a) / 2) * M + ((1 - l a) / 2) * M := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
          gcongr <;> linarith
      _ = M := by ring

/-- Theorem 1.4(b), upper bound. -/
theorem IsSystem.norm_real_mult_le [CompleteSpace H] {P : ι → H →L[𝕜] H} (h : IsSystem P) {t : ι → ℝ}
    (ht : ∀ i, ‖P i‖ ≤ 1 + t i) {d : ℝ} (hd : ∀ S : Finset ι, min (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i) ≤ d)
    {l : ι → ℝ} (hl : ∀ i, |l i| ≤ 1) : ‖∑ i, ((l i : ℝ) : 𝕜) • P i‖ ≤ rho d := by
  let _ : NormedSpace ℝ (H →L[𝕜] H) := NormedSpace.restrictScalars ℝ 𝕜 (H →L[𝕜] H)
  have hc : ∀ i, 1 ≤ ‖P i‖ := fun i => one_le_norm (h.idem i) (h.ne i)
  have ht0 : ∀ i, 0 ≤ t i := fun i => by linarith [hc i, ht i]
  have hd0 : 0 ≤ d := by
    refine le_trans ?_ (hd ∅)
    exact le_min (by simp) (Finset.sum_nonneg fun i _ => ht0 i)
  have hd' : ∀ S : Finset ι, min (∑ i ∈ S, (‖P i‖ - 1)) (∑ i ∈ Sᶜ, (‖P i‖ - 1)) ≤ d := fun S =>
    (min_le_min (Finset.sum_le_sum fun i _ => by linarith [ht i])
      (Finset.sum_le_sum fun i _ => by linarith [ht i])).trans (hd S)
  have := cube P (h.norm_sign_le hd0 hd') univ l (by simp) (fun i _ => hl i)
  have e : ∀ i, ((l i : ℝ) : 𝕜) • P i = l i • P i := fun i => rfl
  simpa only [e] using this

end systems

section constructions
variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [DecidableEq ι] [Fintype ι]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
local notation "E" => EuclideanSpace 𝕜 ι

/-! ## 5. Constructions -/

/-- `1 + a v v* + b w w*`. -/
noncomputable def Bop (v w : E) (a b : ℝ) : E →ₗ[𝕜] E where
  toFun x := x + (((a : 𝕜) * ⟪v, x⟫) • v + ((b : 𝕜) * ⟪w, x⟫) • w)
  map_add' x y := by
    simp only [inner_add_right, mul_add, add_smul]; abel
  map_smul' c x := by
    simp only [inner_smul_right, smul_add, smul_smul, RingHom.id_apply]
    congr 2 <;> congr 1 <;> ring

theorem Bop_apply (v w : E) (a b : ℝ) (x : E) :
    Bop v w a b x = x + (((a : 𝕜) * ⟪v, x⟫) • v + ((b : 𝕜) * ⟪w, x⟫) • w) := rfl

variable {v w : EuclideanSpace 𝕜 ι}

theorem Bop_symm (a b : ℝ) (x y : E) : ⟪Bop v w a b x, y⟫ = ⟪x, Bop v w a b y⟫ := by
  simp only [Bop_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_mul,
    RCLike.conj_ofReal, inner_conj_symm]
  ring

theorem Bop_v (hv : ‖v‖ = 1) (hvw : ⟪v, w⟫ = 0) (a b : ℝ) (x : E) :
    ⟪v, Bop v w a b x⟫ = (1 + (a : 𝕜)) * ⟪v, x⟫ := by
  simp only [Bop_apply, inner_add_right, inner_smul_right, hvw, inner_self_eq_norm_sq_to_K, hv]
  simp; ring

theorem Bop_w (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0) (a b : ℝ) (x : E) :
    ⟪w, Bop v w a b x⟫ = (1 + (b : 𝕜)) * ⟪w, x⟫ := by
  have : ⟪w, v⟫ = 0 := by rw [← inner_conj_symm, hvw, map_zero]
  simp only [Bop_apply, inner_add_right, inner_smul_right, this, inner_self_eq_norm_sq_to_K, hw]
  simp; ring

theorem Bop_comp (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0) (a b a' b' : ℝ) (x : E) :
    Bop v w a b (Bop v w a' b' x) = Bop v w (a + a' + a * a') (b + b' + b * b') x := by
  rw [Bop_apply, Bop_v hv hvw, Bop_w hw hvw, Bop_apply, Bop_apply]
  have e1 : ((a + a' + a * a' : ℝ) : 𝕜) * ⟪v, x⟫ = (a : 𝕜) * ((1 + (a' : 𝕜)) * ⟪v, x⟫) + (a' : 𝕜) * ⟪v, x⟫ := by
    push_cast; ring
  have e2 : ((b + b' + b * b' : ℝ) : 𝕜) * ⟪w, x⟫ = (b : 𝕜) * ((1 + (b' : 𝕜)) * ⟪w, x⟫) + (b' : 𝕜) * ⟪w, x⟫ := by
    push_cast; ring
  rw [e1, e2, add_smul, add_smul]; abel

theorem Bop_zero (x : E) : Bop v w 0 0 x = x := by simp [Bop_apply]

theorem Bop_norm_sq (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0) (a b : ℝ) (x : E) :
    ‖Bop v w a b x‖ ^ 2 = ‖x‖ ^ 2 + (2 * a + a ^ 2) * ‖⟪v, x⟫‖ ^ 2 + (2 * b + b ^ 2) * ‖⟪w, x⟫‖ ^ 2 := by
  have h1 : ((‖Bop v w a b x‖ ^ 2 : ℝ) : 𝕜) = ⟪x, Bop v w (a + a + a * a) (b + b + b * b) x⟫ := by
    rw [← Bop_comp hv hw hvw, ← Bop_symm, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : ⟪x, Bop v w (a + a + a * a) (b + b + b * b) x⟫
      = ((‖x‖ ^ 2 + (2 * a + a ^ 2) * ‖⟪v, x⟫‖ ^ 2 + (2 * b + b ^ 2) * ‖⟪w, x⟫‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Bop_apply, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, ← inner_conj_symm x v, ← inner_conj_symm x w, mul_assoc, mul_assoc,
      RCLike.mul_conj, RCLike.mul_conj]
    push_cast; ring
  rw [h2] at h1
  exact_mod_cast h1

theorem expand (c : E) : ∑ i, c i • (EuclideanSpace.single i (1 : 𝕜) : E) = c := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- A complete biorthogonal system in `𝕜^ι`. -/
structure IsBiorth (x y : ι → E) : Prop where
  biorth : ∀ i j, ⟪y i, x j⟫ = if i = j then 1 else 0
  complete : ∀ z, ∑ i, ⟪y i, z⟫ • x i = z

/-- Lemma 3.1 (the block). -/
theorem block [Nonempty ι] {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i) {ζ : ι → 𝕜} (hζ : ∀ i, ‖ζ i‖ = 1)
    (h0 : ∑ i, (τ i : 𝕜) * ζ i = 0) :
    ∃ x y : ι → E, IsBiorth x y ∧ (∀ i, ‖x i‖ ^ 2 = 1 + τ i) ∧ (∀ i, ‖y i‖ ^ 2 = 1 + τ i) ∧
      ∃ z : E, z ≠ 0 ∧ rho ((∑ i, τ i) / 2) * ‖z‖ ≤ ‖∑ i, (starRingEnd 𝕜) (ζ i) • ⟪y i, z⟫ • x i‖ := by
  set T := ∑ i, τ i with hT
  have hTn : 0 ≤ T := Finset.sum_nonneg fun i _ => hτ i
  by_cases hT0 : T = 0
  · have hz : ∀ i, τ i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hτ i).mp hT0 i (Finset.mem_univ i)
    refine ⟨fun i => EuclideanSpace.single i 1, fun i => EuclideanSpace.single i 1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i j
      simp [EuclideanSpace.inner_single_left, Pi.single_apply]
    · intro z
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
      exact expand z
    · intro i; simp [hz]
    · intro i; simp [hz]
    · obtain ⟨i⟩ := ‹Nonempty ι›
      refine ⟨EuclideanSpace.single i 1, by simp, ?_⟩
      rw [hT0, zero_div, rho_zero, Finset.sum_eq_single i]
      · simp [EuclideanSpace.inner_single_left, norm_smul, hζ]
      · intro j _ hj
        simp [EuclideanSpace.inner_single_left, Pi.single_apply, hj]
      · simp
  have hTp : 0 < T := lt_of_le_of_ne hTn (Ne.symm hT0)
  set R := rho (T / 2) with hR
  have hRp : 0 < R := lt_of_lt_of_le one_pos (one_le_rho (by linarith))
  have hRi : R + R⁻¹ = 2 + T := by rw [hR, rho_add_inv (by linarith)]; ring
  set r := √R with hr
  have hrp : 0 < r := Real.sqrt_pos.mpr hRp
  have hr2 : r ^ 2 = R := Real.sq_sqrt hRp.le
  let v : E := WithLp.toLp 2 fun i => ((√(τ i / T) : ℝ) : 𝕜)
  let w : E := WithLp.toLp 2 fun i => ((√(τ i / T) : ℝ) : 𝕜) * ζ i
  have vi : ∀ i, v i = ((√(τ i / T) : ℝ) : 𝕜) := fun i => rfl
  have wi : ∀ i, w i = ((√(τ i / T) : ℝ) : 𝕜) * ζ i := fun i => rfl
  have qs : ∀ i, √(τ i / T) ^ 2 = τ i / T := fun i => Real.sq_sqrt (div_nonneg (hτ i) hTn)
  have hvi : ∀ i, ‖v i‖ ^ 2 = τ i / T := fun i => by rw [vi, RCLike.norm_ofReal, sq_abs, qs]
  have hwi : ∀ i, ‖w i‖ ^ 2 = τ i / T := fun i => by
    rw [wi, norm_mul, hζ, mul_one, RCLike.norm_ofReal, sq_abs, qs]
  have hsum : ∑ i, τ i / T = 1 := by rw [← Finset.sum_div, div_self hT0]
  have hv : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp only [hvi, hsum]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).mp this
  have hw : ‖w‖ = 1 := by
    have : ‖w‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp only [hwi, hsum]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp this
  have hvw : ⟪v, w⟫ = 0 := by
    rw [PiLp.inner_apply]
    have : ∀ i, ⟪v i, w i⟫ = (T : 𝕜)⁻¹ * ((τ i : 𝕜) * ζ i) := fun i => by
      rw [RCLike.inner_apply, vi, wi, RCLike.conj_ofReal, mul_right_comm, ← RCLike.ofReal_mul,
        ← sq, qs]
      push_cast; ring
    simp only [this]
    rw [← Finset.mul_sum, h0, mul_zero]
  have hwv : ⟪w, v⟫ = 0 := by rw [← inner_conj_symm, hvw, map_zero]
  set a := r - 1 with ha
  set b := r⁻¹ - 1 with hb
  have hab : a + b + a * b = 0 := by rw [ha, hb]; field_simp; ring
  have hba : b + a + b * a = 0 := by linear_combination hab
  have inv1 : ∀ z, Bop v w a b (Bop v w b a z) = z := fun z => by
    rw [Bop_comp hv hw hvw, hab, hba, Bop_zero]
  have inv2 : ∀ z, Bop v w b a (Bop v w a b z) = z := fun z => by
    rw [Bop_comp hv hw hvw, hab, hba, Bop_zero]
  let ε : ι → E := fun i => EuclideanSpace.single i 1
  have hε : ∀ i (z : E), ⟪ε i, z⟫ = z i := fun i z => by simp [ε, EuclideanSpace.inner_single_left]
  have hε' : ∀ i (z : E), ‖⟪z, ε i⟫‖ = ‖z i‖ := fun i z => by
    rw [← inner_conj_symm, RCLike.norm_conj, hε]
  have hcoef : ∀ i z, ⟪Bop v w b a (ε i), z⟫ = (Bop v w b a z) i := fun i z => by rw [Bop_symm, hε]
  have hsyn : ∀ c : E, ∑ i, c i • Bop v w a b (ε i) = Bop v w a b c := fun c => by
    conv_rhs => rw [← expand c, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  have e1 : (2 * a + a ^ 2) + (2 * b + b ^ 2) = T := by
    have h1 : 2 * a + a ^ 2 = R - 1 := by rw [ha, ← hr2]; ring
    have h2 : 2 * b + b ^ 2 = R⁻¹ - 1 := by rw [hb, ← hr2]; ring
    rw [h1, h2]; linear_combination hRi
  have hεn : ∀ i, ‖ε i‖ ^ 2 = 1 := fun i => by simp [ε]
  refine ⟨fun i => Bop v w a b (ε i), fun i => Bop v w b a (ε i), ⟨?_, ?_⟩, ?_, ?_, w, ?_, ?_⟩
  · intro i j
    rw [hcoef, inv2]
    simp [ε, Pi.single_apply]
  · intro z
    simp only [hcoef]
    rw [hsyn, inv1]
  · intro i
    rw [Bop_norm_sq hv hw hvw, hε', hε', hvi, hwi, hεn]
    have : 1 + (2 * a + a ^ 2) * (τ i / T) + (2 * b + b ^ 2) * (τ i / T) = 1 + T * (τ i / T) := by
      rw [← e1]; ring
    rw [this]; field_simp
  · intro i
    rw [Bop_norm_sq hv hw hvw, hε', hε', hvi, hwi, hεn]
    have : 1 + (2 * b + b ^ 2) * (τ i / T) + (2 * a + a ^ 2) * (τ i / T) = 1 + T * (τ i / T) := by
      rw [← e1]; ring
    rw [this]; field_simp
  · intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
  · have hBw : Bop v w b a w = (r : 𝕜) • w := by
      rw [Bop_apply, hvw, inner_self_eq_norm_sq_to_K, hw, ha]
      push_cast
      simp only [mul_zero, zero_smul, zero_add, one_pow, mul_one, sub_smul, one_smul]
      abel
    have hBv : Bop v w a b ((r : 𝕜) • v) = ((R : ℝ) : 𝕜) • v := by
      rw [map_smul, Bop_apply, hwv, inner_self_eq_norm_sq_to_K, hv, ha, ← hr2]
      push_cast
      simp only [mul_zero, zero_smul, add_zero, one_pow, mul_one, sub_smul, one_smul, sq, mul_smul]
      congr 1; abel
    have hterm : ∀ i, (starRingEnd 𝕜) (ζ i) • ⟪Bop v w b a (ε i), w⟫ • Bop v w a b (ε i)
        = ((r : 𝕜) • v) i • Bop v w a b (ε i) := fun i => by
      rw [hcoef, hBw, smul_smul]
      congr 1
      have h1 : (starRingEnd 𝕜) (ζ i) * ζ i = 1 := by rw [RCLike.conj_mul, hζ]; simp
      have h2 : ((r : 𝕜) • w) i = (r : 𝕜) * w i := rfl
      have h3 : ((r : 𝕜) • v) i = (r : 𝕜) * v i := rfl
      rw [h2, h3, wi, vi]
      linear_combination ((r : 𝕜) * ((√(τ i / T) : ℝ) : 𝕜)) * h1
    simp only [hterm]
    rw [hsyn, hBv, norm_smul, hv, hw, RCLike.norm_ofReal, abs_of_pos hRp]

/-- The rank one operators of a biorthogonal system. -/
noncomputable def rk (x y : ι → E) (i : ι) : E →L[𝕜] E := (innerSL 𝕜 (y i)).smulRight (x i)

theorem rk_apply (x y : ι → E) (i : ι) (z : E) : rk x y i z = ⟪y i, z⟫ • x i := rfl

theorem norm_rk (x y : ι → E) (i : ι) : ‖rk x y i‖ = ‖y i‖ * ‖x i‖ := by
  rw [rk, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]

theorem IsBiorth.system {x y : ι → E} (h : IsBiorth x y) : IsSystem (rk x y) where
  ne i h0 := by
    have h1 : rk x y i (x i) = x i := by rw [rk_apply, h.biorth, ite_eq_left rfl, one_smul]
    rw [h0] at h1
    have h2 := h.biorth i i
    rw [ite_eq_left rfl, ← h1] at h2
    simp at h2
  idem i := by
    ext1 z
    change rk x y i (rk x y i z) = rk x y i z
    rw [rk_apply, rk_apply, inner_smul_right, h.biorth, ite_eq_left rfl, mul_one]
  ann i j hij := by
    ext1 z
    change rk x y i (rk x y j z) = 0
    rw [rk_apply, rk_apply, inner_smul_right, h.biorth, ite_eq_right hij, mul_zero, zero_smul]
  sum_one := by
    ext1 z
    rw [_root_.sum_apply]
    exact h.complete z

/-- Lemma 3.1 for operators. -/
theorem block_system [Nonempty ι] {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i) {ζ : ι → 𝕜} (hζ : ∀ i, ‖ζ i‖ = 1)
    (h0 : ∑ i, (τ i : 𝕜) * ζ i = 0) :
    ∃ P : ι → E →L[𝕜] E, IsSystem P ∧ (∀ i, ‖P i‖ = 1 + τ i) ∧
      ‖∑ i, (starRingEnd 𝕜) (ζ i) • P i‖ = rho ((∑ i, τ i) / 2) := by
  obtain ⟨x, y, hb, hx, hy, z, hz, hzn⟩ := block hτ hζ h0
  have hn : ∀ i, ‖rk x y i‖ = 1 + τ i := fun i => by
    have h1 : ‖y i‖ = ‖x i‖ := by
      rw [← abs_of_nonneg (norm_nonneg (y i)), ← abs_of_nonneg (norm_nonneg (x i))]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by rw [hx, hy])
    rw [norm_rk, h1, ← sq, hx]
  refine ⟨rk x y, hb.system, hn, le_antisymm ?_ ?_⟩
  · have := hb.system.norm_mult_le (l := fun i => (starRingEnd 𝕜) (ζ i)) (fun i => by simp [hζ])
    simpa [hn] using this
  · have h1 := (∑ i, (starRingEnd 𝕜) (ζ i) • rk x y i).le_opNorm z
    have h2 : (∑ i, (starRingEnd 𝕜) (ζ i) • rk x y i) z = ∑ i, (starRingEnd 𝕜) (ζ i) • ⟪y i, z⟫ • x i := by
      rw [_root_.sum_apply]; rfl
    rw [h2] at h1
    exact le_of_mul_le_mul_right (hzn.trans h1) (norm_pos_iff.mpr hz)

theorem sign_split {V : Type*} [AddCommGroup V] [Module 𝕜 V] (S : Finset ι) (A : ι → V) :
    ∑ i, (starRingEnd 𝕜) (if i ∈ S then (1 : 𝕜) else -1) • A i = (∑ i ∈ S, A i) - ∑ i ∈ Sᶜ, A i := by
  rw [← Finset.sum_add_sum_compl S, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have : i ∉ S := by simpa using hi
    simp [this]

/-- Lemma 3.1 for signs: `‖P_S‖ = 1 + τ(S)` if `τ(S) = τ(Sᶜ)`. -/
theorem block_sign {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i) {S : Finset ι} (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) (h0 : ∑ i ∈ S, τ i = ∑ i ∈ Sᶜ, τ i) :
    ∃ P : ι → E →L[𝕜] E, IsSystem P ∧ (∀ i, ‖P i‖ = 1 + τ i) ∧
      ‖∑ i ∈ S, P i‖ = 1 + ∑ i ∈ S, τ i ∧
      ‖(∑ i ∈ S, P i) - ∑ i ∈ Sᶜ, P i‖ = rho (∑ i ∈ S, τ i) := by
  have : Nonempty ι := ⟨hS.choose⟩
  let ζ : ι → 𝕜 := fun i => if i ∈ S then 1 else -1
  have hz : ∑ i, (τ i : 𝕜) * ζ i = 0 := by
    have h1 : ∀ i, (τ i : 𝕜) * ζ i = (starRingEnd 𝕜) (ζ i) • (τ i : 𝕜) := fun i => by
      by_cases hi : i ∈ S <;> simp [ζ, hi]
    simp only [h1]
    rw [sign_split, ← RCLike.ofReal_sum, ← RCLike.ofReal_sum, h0, sub_self]
  obtain ⟨P, hP, hn, hr⟩ := block_system (𝕜 := 𝕜) hτ (ζ := ζ) (fun i => by
    by_cases hi : i ∈ S <;> simp [ζ, hi]) hz
  have hT : (∑ i, τ i) / 2 = ∑ i ∈ S, τ i := by
    rw [← Finset.sum_add_sum_compl S, ← h0]; ring
  have hr' := sign_split (𝕜 := 𝕜) S P
  rw [show (∑ i, (starRingEnd 𝕜) (ζ i) • P i) = _ from hr', hT] at hr
  have hs0 : 0 ≤ ∑ i ∈ S, τ i := Finset.sum_nonneg fun i _ => hτ i
  refine ⟨P, hP, hn, le_antisymm ?_ ?_, hr⟩
  · have := hP.norm_sum_le hS
    simpa [hn] using this
  · by_contra hlt
    push Not at hlt
    have h1 := norm_refl_le (hP.sum_idem S) (hP.sum_ne hS)
    rw [← hP.compl, hr] at h1
    have h2 := one_le_norm (hP.sum_idem S) (hP.sum_ne hS)
    have := rho_strict (s := ‖∑ i ∈ S, P i‖ - 1) (t := ∑ i ∈ S, τ i) (by linarith) (by linarith)
    linarith

omit [DecidableEq ι] [Fintype ι] in
theorem fill {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (A : Finset ι) {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ ∑ i ∈ A, t i) :
    ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i) ∧ (∀ i, τ i ≤ t i) ∧ ∑ i ∈ A, τ i = s := by
  by_cases hA : ∑ i ∈ A, t i = 0
  · exact ⟨fun _ => 0, fun _ => le_rfl, ht, by simp; linarith⟩
  have hp : 0 < ∑ i ∈ A, t i := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => ht i) (Ne.symm hA)
  refine ⟨fun i => s / (∑ i ∈ A, t i) * t i, fun i => mul_nonneg (by positivity) (ht i), fun i => ?_, ?_⟩
  · exact mul_le_of_le_one_left (ht i) ((div_le_one hp).mpr hs)
  · rw [← Finset.mul_sum, div_mul_cancel₀ _ hA]

/-- Theorem 1.4(b), sharpness: `P_S` and the reflection. -/
theorem real_sharp {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) {S : Finset ι} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    ∃ P : ι → E →L[𝕜] E, IsSystem P ∧ (∀ i, ‖P i‖ ≤ 1 + t i) ∧
      ‖∑ i ∈ S, P i‖ = 1 + min (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i) ∧
      ‖(∑ i ∈ S, P i) - ∑ i ∈ Sᶜ, P i‖ = rho (min (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i)) := by
  set s := min (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i) with hs
  have hs0 : 0 ≤ s := le_min (Finset.sum_nonneg fun i _ => ht i) (Finset.sum_nonneg fun i _ => ht i)
  obtain ⟨τ₁, h1, h2, h3⟩ := fill ht S hs0 (min_le_left _ _)
  obtain ⟨τ₂, g1, g2, g3⟩ := fill ht Sᶜ hs0 (min_le_right _ _)
  let τ : ι → ℝ := fun i => if i ∈ S then τ₁ i else τ₂ i
  have e1 : ∑ i ∈ S, τ i = s := by
    rw [← h3]; exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
  have e2 : ∑ i ∈ Sᶜ, τ i = s := by
    rw [← g3]; exact Finset.sum_congr rfl fun i hi => ite_eq_right (by simpa using hi)
  obtain ⟨P, hP, hn, a, b⟩ := block_sign (𝕜 := 𝕜) (τ := τ) (fun i => by
    by_cases hi : i ∈ S <;> simp [τ, hi, h1, g1]) hS hS' (by rw [e1, e2])
  rw [e1] at a b
  refine ⟨P, hP, fun i => ?_, a, b⟩
  rw [hn]
  by_cases hi : i ∈ S <;> simp [τ, hi, h2, g2]

end constructions

/-! ## 6. Polygons and complex multipliers -/
section polygons
open Complex

theorem two_sides {α β r : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (h1 : α - r ≤ β) (h2 : r - α ≤ β)
    (h3 : β ≤ α + r) : ∃ z₁ z₂ : ℂ, ‖z₁‖ = 1 ∧ ‖z₂‖ = 1 ∧ (α : ℂ) * z₁ + (β : ℂ) * z₂ = r := by
  by_cases ha : α = 0
  · refine ⟨1, 1, by simp, by simp, ?_⟩
    have : β = r := by rw [ha] at h2 h3; linarith
    rw [ha, this]; simp
  by_cases hr0 : r = 0
  · refine ⟨1, -1, by simp, by simp, ?_⟩
    have : β = α := by rw [hr0] at h1 h3; linarith
    rw [hr0, this]; simp
  have ap : 0 < α := lt_of_le_of_ne hα (Ne.symm ha)
  have rp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  set x := (α ^ 2 + r ^ 2 - β ^ 2) / (2 * r * α) with hx
  have hxe : 2 * r * α * x = α ^ 2 + r ^ 2 - β ^ 2 := by rw [hx]; field_simp
  have k1 : 0 ≤ (β - (α - r)) * (β + (α - r)) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ (α + r - β) * (α + r + β) := mul_nonneg (by linarith) (by linarith)
  have hp : 0 < 2 * r * α := by positivity
  have x1 : x ≤ 1 := by
    by_contra h; push Not at h; nlinarith [mul_lt_mul_of_pos_left h hp]
  have x2 : -1 ≤ x := by
    by_contra h; push Not at h; nlinarith [mul_lt_mul_of_pos_left h hp]
  set y := √(1 - x ^ 2) with hy
  have hy2 : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  set z₁ : ℂ := ⟨x, y⟩ with hz1
  have n1 : ‖z₁‖ = 1 := by
    have : ‖z₁‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_mk]; linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z₁) two_ne_zero).mp this
  have n2 : ‖(r : ℂ) - α * z₁‖ ^ 2 = β ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [hz1, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_sub]
    linear_combination α ^ 2 * hy2 - hxe
  by_cases hb : β = 0
  · refine ⟨z₁, 1, n1, by simp, ?_⟩
    rw [hb] at n2 ⊢
    have : (r : ℂ) - α * z₁ = 0 := by simpa using n2
    rw [sub_eq_zero] at this
    rw [← this]; simp
  · have bp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hb)
    refine ⟨z₁, ((r : ℂ) - α * z₁) / β, n1, ?_, ?_⟩
    · have n3 : ‖(r : ℂ) - α * z₁‖ = β := by
        rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg hβ]
        exact (sq_eq_sq_iff_abs_eq_abs _ _).mp n2
      rw [norm_div, n3, Complex.norm_real, Real.norm_of_nonneg hβ, div_self hb]
    · have : (β : ℂ) ≠ 0 := by exact_mod_cast hb
      field_simp; ring

/-- Lemma 3.2: closed polygons. -/
theorem polygon {ι : Type*} [DecidableEq ι] {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i) (s : Finset ι) :
    ∀ r : ℝ, 0 ≤ r → r ≤ ∑ i ∈ s, τ i → (∀ i ∈ s, τ i ≤ r + ∑ j ∈ s.erase i, τ j) →
    ∃ ζ : ι → ℂ, (∀ i, ‖ζ i‖ = 1) ∧ ∑ i ∈ s, (τ i : ℂ) * ζ i = r := by
  induction s using Finset.induction_on with
  | empty =>
    intro r h0 h1 _
    have : r = 0 := by simp at h1; linarith
    exact ⟨fun _ => 1, by simp, by simp [this]⟩
  | insert a s ha ih =>
    intro r h0 h1 h2
    rw [Finset.sum_insert ha] at h1
    have hs0 : 0 ≤ ∑ i ∈ s, τ i := Finset.sum_nonneg fun i _ => hτ i
    have ha2 := h2 a (Finset.mem_insert_self a s)
    rw [Finset.erase_insert ha] at ha2
    set q := min (τ a + r) (∑ i ∈ s, τ i) with hq
    have q0 : 0 ≤ q := le_min (by linarith [hτ a]) hs0
    obtain ⟨ζ, z1, z2⟩ := ih q q0 (min_le_right _ _) (fun i hi => by
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      have h3 := h2 i (Finset.mem_insert_of_mem hi)
      rw [Finset.erase_insert_of_ne (Ne.symm hia), Finset.sum_insert (by simp [ha])] at h3
      have h4 := Finset.add_sum_erase s τ hi
      have h5 : 0 ≤ ∑ j ∈ s.erase i, τ j := Finset.sum_nonneg fun j _ => hτ j
      rcases min_choice (τ a + r) (∑ i ∈ s, τ i) with h | h <;> rw [hq, h] <;> linarith)
    obtain ⟨u₁, u₂, w1, w2, w3⟩ := two_sides (hτ a) q0 h0
      (le_min (by linarith) (by linarith)) (le_min (by linarith [hτ a]) (by linarith)) (min_le_left _ _)
    refine ⟨fun i => if i = a then u₁ else u₂ * ζ i, fun i => ?_, ?_⟩
    · by_cases hi : i = a <;> simp [hi, w1, w2, z1]
    · rw [Finset.sum_insert ha]
      simp only [ite_true]
      have : ∑ i ∈ s, (τ i : ℂ) * (if i = a then u₁ else u₂ * ζ i) = u₂ * ∑ i ∈ s, (τ i : ℂ) * ζ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ite_eq_right (fun h : i = a => ha (h ▸ hi))]; ring
      rw [this, z2, ← w3]; ring

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Theorem 1.4(a), sharpness when the polygon inequalities hold. -/
theorem complex_sharp [Nonempty ι] {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (hp : ∀ i, t i ≤ ∑ j ∈ univ.erase i, t j) :
    ∃ P : ι → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι, IsSystem P ∧ (∀ i, ‖P i‖ = 1 + t i) ∧
      ∃ l : ι → ℂ, (∀ i, ‖l i‖ = 1) ∧ ‖∑ i, l i • P i‖ = rho ((∑ i, t i) / 2) := by
  obtain ⟨ζ, h1, h2⟩ := polygon ht univ 0 le_rfl (Finset.sum_nonneg fun i _ => ht i)
    (fun i _ => by rw [zero_add]; exact hp i)
  obtain ⟨P, hP, hn, hr⟩ := block_system (𝕜 := ℂ) ht h1 (by simpa using h2)
  exact ⟨P, hP, hn, fun i => (starRingEnd ℂ) (ζ i), fun i => by simp [h1], hr⟩

/-- Theorem 1.4(a), sharpness in general; `i₀` is an index of a largest `t i`. -/
theorem complex_sharp' {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) {i₀ : ι} (hm : ∀ i, t i ≤ t i₀) :
    ∃ P : ι → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι, IsSystem P ∧ (∀ i, ‖P i‖ ≤ 1 + t i) ∧
      ∃ l : ι → ℂ, (∀ i, ‖l i‖ = 1) ∧
        ‖∑ i, l i • P i‖ = rho (min ((∑ i, t i) / 2) (∑ i ∈ univ.erase i₀, t i)) := by
  have : Nonempty ι := ⟨i₀⟩
  set r := ∑ i ∈ univ.erase i₀, t i with hr
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun i _ => ht i
  set τ : ι → ℝ := Function.update t i₀ (min (t i₀) r) with hτ
  have a0 : τ i₀ = min (t i₀) r := by simp [hτ]
  have a1 : ∀ i, i ≠ i₀ → τ i = t i := fun i hi => by rw [hτ, Function.update_of_ne hi]
  have τ0 : ∀ i, 0 ≤ τ i := fun i => by
    by_cases hi : i = i₀
    · rw [hi, a0]; exact le_min (ht _) hr0
    · rw [a1 i hi]; exact ht i
  have τle : ∀ i, τ i ≤ t i := fun i => by
    by_cases hi : i = i₀
    · rw [hi, a0]; exact min_le_left _ _
    · rw [a1 i hi]
  have τr : ∑ i ∈ univ.erase i₀, τ i = r :=
    Finset.sum_congr rfl fun i hi => a1 i (Finset.ne_of_mem_erase hi)
  have hp : ∀ i, τ i ≤ ∑ j ∈ univ.erase i, τ j := fun i => by
    by_cases hi : i = i₀
    · rw [hi, τr, a0]; exact min_le_right _ _
    · have h1 : τ i₀ ≤ ∑ j ∈ univ.erase i, τ j :=
        Finset.single_le_sum (fun j _ => τ0 j) (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩)
      refine le_trans ?_ h1
      rw [a1 i hi, a0]
      refine le_min (hm i) ?_
      exact Finset.single_le_sum (fun j _ => ht j) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  have hs : (∑ i, τ i) / 2 = min ((∑ i, t i) / 2) r := by
    rw [← Finset.add_sum_erase univ τ (Finset.mem_univ i₀), τr, a0,
      ← Finset.add_sum_erase univ t (Finset.mem_univ i₀), ← hr]
    rcases le_total (t i₀) r with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  obtain ⟨P, hP, hn, l, hl, h⟩ := complex_sharp τ0 hp
  exact ⟨P, hP, fun i => by rw [hn]; linarith [τle i], l, hl, by rw [h, hs]⟩

end polygons

section uniform
variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Theorem 1.4(b), sharpness with the maximum over `S`. -/
theorem real_best {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) {i₀ i₁ : ι} (h01 : i₀ ≠ i₁) :
    ∃ S : Finset ι, (∀ S' : Finset ι, min (∑ i ∈ S', t i) (∑ i ∈ S'ᶜ, t i) ≤ min (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i)) ∧
      ∃ P : ι → EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι, IsSystem P ∧ (∀ i, ‖P i‖ ≤ 1 + t i) ∧
        ‖∑ i ∈ S, P i‖ = 1 + min (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i) ∧
        ‖(∑ i ∈ S, P i) - ∑ i ∈ Sᶜ, P i‖ = rho (min (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i)) := by
  let A : Finset (Finset ι) := univ.filter fun S => S.Nonempty ∧ Sᶜ.Nonempty
  have hA : A.Nonempty := ⟨{i₀}, by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨i₀, by simp⟩, ⟨i₁, by simpa using h01.symm⟩⟩⟩
  obtain ⟨S, hS, hmax⟩ := A.exists_max_image (fun S => min (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i)) hA
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  refine ⟨S, fun S' => ?_, real_sharp ht hS.1 hS.2⟩
  by_cases h : S'.Nonempty ∧ S'ᶜ.Nonempty
  · exact hmax S' h
  · have h0 : 0 ≤ min (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i) :=
      le_min (Finset.sum_nonneg fun i _ => ht i) (Finset.sum_nonneg fun i _ => ht i)
    refine le_trans ?_ h0
    rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at h
    rcases h with h | h
    · refine (min_le_left _ _).trans ?_
      rw [h, Finset.sum_empty]
    · refine (min_le_right _ _).trans ?_
      rw [h, Finset.sum_empty]

theorem half_card (S : Finset ι) {d : ℝ} (hd : 0 ≤ d) :
    min (∑ _i ∈ S, d) (∑ _i ∈ Sᶜ, d) ≤ ((Fintype.card ι / 2 : ℕ) : ℝ) * d := by
  simp only [Finset.sum_const, nsmul_eq_mul]
  have h := Finset.card_add_card_compl S
  rcases le_total S.card Sᶜ.card with h1 | h1
  · refine (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ?_ hd)
    exact_mod_cast (by omega : S.card ≤ Fintype.card ι / 2)
  · refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ?_ hd)
    exact_mod_cast (by omega : Sᶜ.card ≤ Fintype.card ι / 2)

/-- Corollary 1.5, upper bounds. -/
theorem uniform_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {P : ι → H →L[𝕜] H} (h : IsSystem P) {c : ℝ} (hc : ∀ i, ‖P i‖ ≤ c) (hk : 2 ≤ Fintype.card ι) :
    (∀ S : Finset ι, ‖∑ i ∈ S, P i‖ ≤ 1 + ((Fintype.card ι / 2 : ℕ) : ℝ) * (c - 1)) ∧
    (∀ l : ι → ℝ, (∀ i, |l i| ≤ 1) →
      ‖∑ i, ((l i : ℝ) : 𝕜) • P i‖ ≤ rho (((Fintype.card ι / 2 : ℕ) : ℝ) * (c - 1))) ∧
    (∀ l : ι → 𝕜, (∀ i, ‖l i‖ ≤ 1) → ‖∑ i, l i • P i‖ ≤ rho ((Fintype.card ι : ℝ) / 2 * (c - 1))) := by
  obtain ⟨i₀, i₁, h01⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ι by omega)
  have hc1 : 0 ≤ c - 1 := by linarith [one_le_norm (h.idem i₀) (h.ne i₀), hc i₀]
  have hct : ∀ i, ‖P i‖ ≤ 1 + (c - 1) := fun i => by linarith [hc i]
  have hB : 0 ≤ ((Fintype.card ι / 2 : ℕ) : ℝ) * (c - 1) := mul_nonneg (Nat.cast_nonneg _) hc1
  refine ⟨fun S => ?_, fun l hl => h.norm_real_mult_le hct (fun S => half_card S hc1) hl, fun l hl => ?_⟩
  · by_cases hS : S.Nonempty
    · by_cases hS' : Sᶜ.Nonempty
      · have h1 := h.norm_sum_le_min hS hS'
        have h2 : min (∑ i ∈ S, (‖P i‖ - 1)) (∑ i ∈ Sᶜ, (‖P i‖ - 1)) ≤ min (∑ _i ∈ S, (c - 1)) (∑ _i ∈ Sᶜ, (c - 1)) :=
          min_le_min (Finset.sum_le_sum fun i _ => by linarith [hc i]) (Finset.sum_le_sum fun i _ => by linarith [hc i])
        linarith [half_card S hc1]
      · have : S = univ := by
          rw [Finset.not_nonempty_iff_eq_empty] at hS'; simpa using hS'
        rw [this, h.sum_one]
        have hone : ‖(1 : H →L[𝕜] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      rw [hS, Finset.sum_empty, norm_zero]; linarith
  · refine (h.norm_mult_le' hct hl h01.symm).trans (rho_mono ?_ ?_)
    · exact le_min (by simp only [Finset.sum_const, nsmul_eq_mul]; positivity)
        (Finset.sum_nonneg fun _ _ => hc1)
    · refine (min_le_left _ _).trans (le_of_eq ?_)
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

/-- Corollary 1.5, the bounds for `P_S` and for signs are attained. -/
theorem uniform_sharp_real {c : ℝ} (hc : 1 ≤ c) (hk : 2 ≤ Fintype.card ι) :
    ∃ P : ι → EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι, IsSystem P ∧ (∀ i, ‖P i‖ ≤ c) ∧
      ∃ S : Finset ι, ‖∑ i ∈ S, P i‖ = 1 + ((Fintype.card ι / 2 : ℕ) : ℝ) * (c - 1) ∧
        ‖(∑ i ∈ S, P i) - ∑ i ∈ Sᶜ, P i‖ = rho (((Fintype.card ι / 2 : ℕ) : ℝ) * (c - 1)) := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (n := Fintype.card ι / 2)
    (by rw [Finset.card_univ]; omega)
  have h := Finset.card_add_card_compl S
  have hc1 : 0 ≤ c - 1 := by linarith
  obtain ⟨P, hP, hn, h1, h2⟩ := real_sharp (𝕜 := 𝕜) (t := fun _ : ι => c - 1) (fun _ => hc1) (S := S)
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  have e : min (∑ _i ∈ S, (c - 1)) (∑ _i ∈ Sᶜ, (c - 1)) = ((Fintype.card ι / 2 : ℕ) : ℝ) * (c - 1) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [min_eq_left, hS]
    refine mul_le_mul_of_nonneg_right ?_ hc1
    exact_mod_cast (by omega : S.card ≤ Sᶜ.card)
  rw [e] at h1 h2
  exact ⟨P, hP, fun i => by have := hn i; linarith, S, h1, h2⟩

/-- Corollary 1.5, the complex bound is attained. -/
theorem uniform_sharp_complex {c : ℝ} (hc : 1 ≤ c) (hk : 2 ≤ Fintype.card ι) :
    ∃ P : ι → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι, IsSystem P ∧ (∀ i, ‖P i‖ = c) ∧
      ∃ l : ι → ℂ, (∀ i, ‖l i‖ = 1) ∧ ‖∑ i, l i • P i‖ = rho ((Fintype.card ι : ℝ) / 2 * (c - 1)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hc1 : 0 ≤ c - 1 := by linarith
  obtain ⟨P, hP, hn, l, hl, h⟩ := complex_sharp (t := fun _ : ι => c - 1) (fun _ => hc1) (fun i => by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have : (1 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card ι - 1)
    nlinarith)
  refine ⟨P, hP, fun i => by rw [hn]; ring, l, hl, ?_⟩
  rw [h]; congr 1
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

end uniform

/-! ## 7. Orthogonal sums and the exact range -/
section range
variable {𝕜 : Type*} [RCLike 𝕜] {κ : Type*} [Fintype κ] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F]

theorem dsum_bound (Q : κ → F →L[𝕜] F) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ b, ‖Q b‖ ≤ M)
    (x : PiLp 2 fun _ : κ => F) : ‖(WithLp.toLp 2 fun b => Q b (x b) : PiLp 2 fun _ : κ => F)‖ ≤ M * ‖x‖ := by
  apply sqle _ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((Q b).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM b) (norm_nonneg _))) 2

/-- The orthogonal sum of operators. -/
noncomputable def dsum (Q : κ → F →L[𝕜] F) : (PiLp 2 fun _ : κ => F) →L[𝕜] (PiLp 2 fun _ : κ => F) :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 fun b => Q b (x b)
      map_add' := fun x y => by ext b; simp
      map_smul' := fun c x => by ext b; simp }
    (∑ b, ‖Q b‖) (dsum_bound Q (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      fun b => Finset.single_le_sum (fun b _ => norm_nonneg (Q b)) (Finset.mem_univ b))

theorem dsum_apply (Q : κ → F →L[𝕜] F) (x : PiLp 2 fun _ : κ => F) (b : κ) : dsum Q x b = Q b (x b) := rfl

theorem dsum_norm_le (Q : κ → F →L[𝕜] F) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ b, ‖Q b‖ ≤ M) : ‖dsum Q‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM0 (dsum_bound Q hM0 hM)

theorem le_dsum_norm [DecidableEq κ] (Q : κ → F →L[𝕜] F) (b : κ) : ‖Q b‖ ≤ ‖dsum Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let y : PiLp 2 fun _ : κ => F := WithLp.toLp 2 (Pi.single b x)
  have yb : y b = x := by simp [y]
  have yn : ‖y‖ = ‖x‖ := by
    have : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single b, yb]
      · intro c _ hc; simp [y, hc]
      · simp
    rw [← abs_of_nonneg (norm_nonneg y), ← abs_of_nonneg (norm_nonneg x)]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp this
  have h1 : ‖dsum Q y b‖ ≤ ‖dsum Q y‖ := PiLp.norm_apply_le _ b
  rw [dsum_apply, yb] at h1
  calc _ ≤ _ := h1
    _ ≤ ‖dsum Q‖ * ‖y‖ := (dsum Q).le_opNorm y
    _ = _ := by rw [yn]

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem dsum_sum (Q : κ → ι → F →L[𝕜] F) (S : Finset ι) :
    ∑ i ∈ S, dsum (fun b => Q b i) = dsum fun b => ∑ i ∈ S, Q b i := by
  ext x b
  simp [dsum_apply, _root_.sum_apply]

theorem dsum_system [DecidableEq κ] [Nonempty κ] {Q : κ → ι → F →L[𝕜] F} (h : ∀ b, IsSystem (Q b)) :
    IsSystem fun i => dsum fun b => Q b i where
  ne i h0 := by
    obtain ⟨b⟩ := ‹Nonempty κ›
    have := le_dsum_norm (fun b => Q b i) b
    rw [h0, norm_zero] at this
    exact (h b).ne i (norm_le_zero_iff.mp this)
  idem i := by
    ext x b
    change Q b i (Q b i (x b)) = Q b i (x b)
    exact app_idem ((h b).idem i) _
  ann i j hij := by
    ext x b
    change Q b i (Q b j (x b)) = 0
    simpa using congrArg (fun T : F →L[𝕜] F => T (x b)) ((h b).ann i j hij)
  sum_one := by
    rw [dsum_sum]
    ext x b
    rw [dsum_apply, (h b).sum_one]; rfl

/-- The block that realizes `‖P i‖ = 1 + t i`, for `i ∈ S`. -/
theorem star_block {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) {S : Finset ι} (hS' : Sᶜ.Nonempty) {s : ℝ}
    (hs0 : 0 ≤ s) (hs' : s ≤ ∑ i ∈ Sᶜ, t i) {i : ι} (hi : i ∈ S) (hl : t i ≤ s + ∑ j ∈ S.erase i, t j) :
    ∃ P : ι → EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι, IsSystem P ∧ (∀ j, ‖P j‖ ≤ 1 + t j) ∧
      ‖P i‖ = 1 + t i ∧ ‖∑ j ∈ S, P j‖ ≤ 1 + s := by
  have hSne : S.Nonempty := ⟨i, hi⟩
  have hr0 : 0 ≤ ∑ j ∈ S.erase i, t j := Finset.sum_nonneg fun j _ => ht j
  set x := max 0 (t i - ∑ j ∈ S.erase i, t j) with hx
  have x0 : 0 ≤ x := le_max_left _ _
  have xs : x ≤ s := max_le hs0 (by linarith)
  have xt : x ≤ t i := max_le (ht i) (by linarith)
  have xr : t i - x ≤ ∑ j ∈ S.erase i, t j := by
    have := le_max_right 0 (t i - ∑ j ∈ S.erase i, t j)
    rw [← hx] at this; linarith
  obtain ⟨τ₁, h1, h2, h3⟩ := fill ht Sᶜ x0 (xs.trans hs')
  obtain ⟨τ₂, g1, g2, g3⟩ := fill ht (S.erase i) (by linarith) xr
  let τ : ι → ℝ := fun j => if j = i then t i else if j ∈ S then τ₂ j else τ₁ j
  have τi : τ i = t i := by simp [τ]
  have τ0 : ∀ j, 0 ≤ τ j := fun j => by
    simp only [τ]; split_ifs <;> [exact ht i; exact g1 j; exact h1 j]
  have τt : ∀ j, τ j ≤ t j := fun j => by
    simp only [τ]; split_ifs with h h'
    · rw [h]
    · exact g2 j
    · exact h2 j
  have e1 : ∑ j ∈ Sᶜ, τ j = x := by
    rw [← h3]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ∉ S := by simpa using hj
    have : j ≠ i := fun h => hj' (h ▸ hi)
    simp [τ, this, hj']
  have e2 : ∑ j ∈ S.erase i, τ j = t i - x := by
    rw [← g3]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_erase.mp hj
    simp [τ, this.1, this.2]
  have e3 : ∑ j ∈ ({i} : Finset ι)ᶜ, τ j = t i := by
    have : ({i} : Finset ι)ᶜ = Sᶜ ∪ S.erase i := by
      ext j; simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
      constructor
      · intro h; by_cases hj : j ∈ S <;> simp [h, hj]
      · rintro (h | h)
        · exact fun e => h (e ▸ hi)
        · exact h.1
    rw [this, Finset.sum_union, e1, e2]
    · ring
    · rw [Finset.disjoint_left]; intro j hj hj'
      simp at hj hj'; exact hj hj'.2
  obtain ⟨c, hc⟩ := hS'
  have hci : c ≠ i := by rintro rfl; simp at hc; exact hc hi
  obtain ⟨P, hP, hn, _, _⟩ := block_sign (𝕜 := 𝕜) τ0 (S := {i}) ⟨i, by simp⟩ ⟨c, by simpa using hci⟩
    (by rw [Finset.sum_singleton, τi, e3])
  refine ⟨P, hP, fun j => by rw [hn]; linarith [τt j], by rw [hn, τi], ?_⟩
  have := hP.norm_sum_le_min hSne ⟨c, hc⟩
  refine this.trans ?_
  have h4 : ∑ j ∈ Sᶜ, (‖P j‖ - 1) = x := by
    rw [← e1]; exact Finset.sum_congr rfl fun j _ => by rw [hn]; ring
  rw [h4]
  linarith [min_le_right (∑ j ∈ S, (‖P j‖ - 1)) x]

/-- The conditions of Theorem 1.3. -/
structure Admissible (t : ι → ℝ) (S : Finset ι) (s : ℝ) : Prop where
  t0 : ∀ i, 0 ≤ t i
  s0 : 0 ≤ s
  up : s ≤ ∑ i ∈ S, t i
  up' : s ≤ ∑ i ∈ Sᶜ, t i
  low : ∀ i ∈ S, t i ≤ s + ∑ j ∈ S.erase i, t j
  low' : ∀ i ∈ Sᶜ, t i ≤ s + ∑ j ∈ Sᶜ.erase i, t j

/-- Theorem 1.3, sufficiency. -/
theorem range_suff {t : ι → ℝ} {S : Finset ι} {s : ℝ} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (h : Admissible t S s) :
    ∃ P : ι → (PiLp 2 fun _ : Option ι => EuclideanSpace 𝕜 ι) →L[𝕜] (PiLp 2 fun _ : Option ι => EuclideanSpace 𝕜 ι),
      IsSystem P ∧ (∀ i, ‖P i‖ = 1 + t i) ∧ ‖∑ i ∈ S, P i‖ = 1 + s := by
  have main : ∃ P : ι → EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι, IsSystem P ∧ (∀ j, ‖P j‖ ≤ 1 + t j) ∧
      ‖∑ j ∈ S, P j‖ = 1 + s := by
    obtain ⟨τ₁, h1, h2, h3⟩ := fill h.t0 S h.s0 h.up
    obtain ⟨τ₂, g1, g2, g3⟩ := fill h.t0 Sᶜ h.s0 h.up'
    let τ : ι → ℝ := fun i => if i ∈ S then τ₁ i else τ₂ i
    have e1 : ∑ i ∈ S, τ i = s := by
      rw [← h3]; exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
    have e2 : ∑ i ∈ Sᶜ, τ i = s := by
      rw [← g3]; exact Finset.sum_congr rfl fun i hi => ite_eq_right (by simpa using hi)
    obtain ⟨P, hP, hn, a, _⟩ := block_sign (𝕜 := 𝕜) (τ := τ) (fun i => by
      by_cases hi : i ∈ S <;> simp [τ, hi, h1, g1]) hS hS' (by rw [e1, e2])
    rw [e1] at a
    refine ⟨P, hP, fun i => ?_, a⟩
    rw [hn]
    by_cases hi : i ∈ S <;> simp [τ, hi, h2, g2]
  have stars : ∀ i, ∃ P : ι → EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι, IsSystem P ∧
      (∀ j, ‖P j‖ ≤ 1 + t j) ∧ ‖P i‖ = 1 + t i ∧ ‖∑ j ∈ S, P j‖ ≤ 1 + s := by
    intro i
    by_cases hi : i ∈ S
    · exact star_block h.t0 hS' h.s0 h.up' hi (h.low i hi)
    · have hi' : i ∈ Sᶜ := by simpa using hi
      obtain ⟨P, hP, a, b, c⟩ := star_block (𝕜 := 𝕜) h.t0 (S := Sᶜ) (by simpa using hS) h.s0
        (by simpa using h.up) hi' (h.low' i hi')
      exact ⟨P, hP, a, b, by rwa [hP.norm_compl hS hS'] at c⟩
  obtain ⟨P₀, m1, m2, m3⟩ := main
  choose P₁ k1 k2 k3 k4 using stars
  let Q : Option ι → ι → EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι := fun b => b.elim P₀ P₁
  have hs0 := h.s0
  refine ⟨fun i => dsum fun b => Q b i, dsum_system fun b => ?_, fun i => le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · cases b with
    | none => exact m1
    | some i => exact k1 i
  · refine dsum_norm_le _ (by linarith [h.t0 i]) fun b => ?_
    cases b with
    | none => exact m2 i
    | some j => exact k2 j i
  · rw [← k3 i]; exact le_dsum_norm (fun b => Q b i) (some i)
  · rw [dsum_sum]
    refine dsum_norm_le _ (by linarith) fun b => ?_
    cases b with
    | none => exact m3.le
    | some i => exact k4 i
  · rw [dsum_sum, ← m3]; exact le_dsum_norm (fun b => ∑ i ∈ S, Q b i) none

/-- Theorem 1.3, necessity, in every Hilbert space. -/
theorem range_nec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {P : ι → H →L[𝕜] H} (h : IsSystem P) {S : Finset ι} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    Admissible (fun i => ‖P i‖ - 1) S (‖∑ i ∈ S, P i‖ - 1) where
  t0 i := by have := one_le_norm (h.idem i) (h.ne i); linarith
  s0 := by have := one_le_norm (h.sum_idem S) (h.sum_ne hS); linarith
  up := by have := h.norm_sum_le hS; linarith
  up' := by have := h.norm_sum_le hS'; rw [h.norm_compl hS hS'] at this; linarith
  low i hi := h.norm_le_add hS' hi
  low' i hi := by
    have := h.norm_le_add (S := Sᶜ) (by simpa using hS) hi
    rwa [h.norm_compl hS hS'] at this

/-- Theorem 1.3. -/
theorem range_iff {t : ι → ℝ} {S : Finset ι} {s : ℝ} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    (∃ P : ι → (PiLp 2 fun _ : Option ι => EuclideanSpace 𝕜 ι) →L[𝕜] (PiLp 2 fun _ : Option ι => EuclideanSpace 𝕜 ι),
      IsSystem P ∧ (∀ i, ‖P i‖ = 1 + t i) ∧ ‖∑ i ∈ S, P i‖ = 1 + s) ↔ Admissible t S s := by
  refine ⟨fun ⟨P, hP, h1, h2⟩ => ?_, range_suff hS hS'⟩
  have h := range_nec hP hS hS'
  have e : (fun i => ‖P i‖ - 1) = t := by ext i; rw [h1]; ring
  rw [e, h2] at h
  simpa using h

/-- The polygon inequality gives a nonempty range. -/
theorem range_nonempty {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (hp : ∀ i, t i ≤ ∑ j ∈ univ.erase i, t j)
    (S : Finset ι) : Admissible t S (min (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i)) where
  t0 := ht
  s0 := le_min (Finset.sum_nonneg fun i _ => ht i) (Finset.sum_nonneg fun i _ => ht i)
  up := min_le_left _ _
  up' := min_le_right _ _
  low i hi := by
    have h1 := Finset.add_sum_erase S t hi
    have h2 : 0 ≤ ∑ j ∈ S.erase i, t j := Finset.sum_nonneg fun j _ => ht j
    have h3 := Finset.add_sum_erase univ t (Finset.mem_univ i)
    have h4 := Finset.sum_add_sum_compl S t
    have := hp i
    rcases min_choice (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i) with h | h <;> rw [h] <;> linarith
  low' i hi := by
    have h1 := Finset.add_sum_erase Sᶜ t hi
    have h2 : 0 ≤ ∑ j ∈ Sᶜ.erase i, t j := Finset.sum_nonneg fun j _ => ht j
    have h3 := Finset.add_sum_erase univ t (Finset.mem_univ i)
    have h4 := Finset.sum_add_sum_compl S t
    have := hp i
    rcases min_choice (∑ i ∈ S, t i) (∑ i ∈ Sᶜ, t i) with h | h <;> rw [h] <;> linarith

end range

/-! ## 8. Almost Auerbach systems -/
section auerbach
variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {ι : Type*} [DecidableEq ι]
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Corollary 1.5(a): the renormalized synthesis map has distortion at most `ρ(½ ε(J))`, for all finite `J`. -/
theorem auerbach_distortion {x y : ι → H} (hb : ∀ i j, ⟪y i, x j⟫ = if i = j then 1 else 0) {ε : ι → ℝ}
    (hε : ∀ i, ‖x i‖ * ‖y i‖ ≤ 1 + ε i) (J : Finset ι) (a b : ι → 𝕜) :
    ‖∑ i ∈ J, a i • ((√(‖x i‖ * ‖y i‖) / ‖x i‖ : ℝ) : 𝕜) • x i‖ * √(∑ i ∈ J, ‖b i‖ ^ 2) ≤
      rho ((∑ i ∈ J, ε i) / 2) * ‖∑ i ∈ J, b i • ((√(‖x i‖ * ‖y i‖) / ‖x i‖ : ℝ) : 𝕜) • x i‖ *
        √(∑ i ∈ J, ‖a i‖ ^ 2) := by
  set c : ι → ℝ := fun i => ‖x i‖ * ‖y i‖ with hc
  have c1 : ∀ i, 1 ≤ c i := fun i => by
    have h1 := norm_inner_le_norm (𝕜 := 𝕜) (y i) (x i)
    rw [hb, ite_eq_left rfl, norm_one] at h1
    simp only [hc]; linarith
  have xp : ∀ i, 0 < ‖x i‖ := fun i => by
    rw [norm_pos_iff]; intro h
    have := hb i i; rw [h] at this; simp at this
  have cs : ∀ i, √(c i) ^ 2 = c i := fun i => Real.sq_sqrt (by linarith [c1 i])
  set v : ι → H := fun i => ((√(c i) / ‖x i‖ : ℝ) : 𝕜) • x i with hv
  have hvn : ∀ i, ‖v i‖ ^ 2 = c i := fun i => by
    have := xp i
    simp only [hv]
    rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs, div_pow, cs]; field_simp
  have hyv : ∀ i j, ⟪y j, v i⟫ = if i = j then ((√(c j) / ‖x j‖ : ℝ) : 𝕜) else 0 := fun i j => by
    simp only [hv]
    rw [inner_smul_right, hb]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hd : ∀ (a : EuclideanSpace 𝕜 J) j, ‖a j‖ ^ 2 ≤ c j * ‖∑ i : J, a i • v i‖ ^ 2 := fun a j => by
    have h1 : ⟪y j, ∑ i : J, a i • v i⟫ = a j * ((√(c j) / ‖x j‖ : ℝ) : 𝕜) := by
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, hyv, ite_eq_left rfl]
      · intro i _ hij
        rw [inner_smul_right, hyv, ite_eq_right (fun h => hij (Subtype.ext h)), mul_zero]
      · simp
    have h2 := norm_inner_le_norm (𝕜 := 𝕜) (y j) (∑ i : J, a i • v i)
    rw [h1, norm_mul, RCLike.norm_ofReal] at h2
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    have := xp j
    have cp : 0 < c j := by linarith [c1 j]
    rw [mul_pow, sq_abs, div_pow, cs, mul_pow] at h3
    have h4 : ‖a j‖ ^ 2 * c j ≤ (c j * ‖∑ i : J, a i • v i‖ ^ 2) * c j := by
      calc ‖a j‖ ^ 2 * c j = (‖a j‖ ^ 2 * (c j / ‖x j‖ ^ 2)) * ‖x j‖ ^ 2 := by field_simp
        _ ≤ (‖y j‖ ^ 2 * ‖∑ i : J, a i • v i‖ ^ 2) * ‖x j‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by simp only [hc]; ring
    exact le_of_mul_le_mul_right h4 cp
  have hD := distortion (v := fun i : J => v i) (c := fun i : J => c i) (fun i => c1 i) (fun i => hvn i) hd
    (WithLp.toLp 2 fun i : J => a i) (WithLp.toLp 2 fun i : J => b i)
  have es : ∀ a : ι → 𝕜, ∑ i : J, (WithLp.toLp 2 fun i : J => a i : EuclideanSpace 𝕜 J) i • v i
      = ∑ i ∈ J, a i • v i := fun a => Finset.sum_coe_sort J fun i => a i • v i
  have en : ∀ a : ι → 𝕜, ‖(WithLp.toLp 2 fun i : J => a i : EuclideanSpace 𝕜 J)‖ = √(∑ i ∈ J, ‖a i‖ ^ 2) :=
    fun a => by
      rw [EuclideanSpace.norm_eq]
      congr 1
      exact Finset.sum_coe_sort J fun i => ‖a i‖ ^ 2
  have eT : ∑ j : J, (c j - 1) = ∑ i ∈ J, (c i - 1) := Finset.sum_coe_sort J fun i => c i - 1
  rw [es, es, en, en, eT] at hD
  refine hD.trans ?_
  have : rho ((∑ i ∈ J, (c i - 1)) / 2) ≤ rho ((∑ i ∈ J, ε i) / 2) := by
    apply rho_mono
    · have := Finset.sum_nonneg fun i (_ : i ∈ J) => sub_nonneg.mpr (c1 i)
      linarith
    · have := Finset.sum_le_sum fun i (_ : i ∈ J) => (show c i - 1 ≤ ε i by linarith [hε i])
      linarith
  gcongr

/-- Corollary 1.5(b): complex multipliers. -/
theorem auerbach_mult {x y : ι → H} (hb : ∀ i j, ⟪y i, x j⟫ = if i = j then 1 else 0) {ε : ι → ℝ}
    (hε : ∀ i, ‖x i‖ * ‖y i‖ ≤ 1 + ε i) (J : Finset ι) (a l : ι → 𝕜) (hl : ∀ i, ‖l i‖ ≤ 1) :
    ‖∑ i ∈ J, (l i * a i) • x i‖ ≤ rho ((∑ i ∈ J, ε i) / 2) * ‖∑ i ∈ J, a i • x i‖ := by
  have xp : ∀ i, 0 < ‖x i‖ := fun i => by
    rw [norm_pos_iff]; intro h
    have := hb i i; rw [h] at this; simp at this
  have c1 : ∀ i, 1 ≤ ‖x i‖ * ‖y i‖ := fun i => by
    have h1 := norm_inner_le_norm (𝕜 := 𝕜) (y i) (x i)
    rw [hb, ite_eq_left rfl, norm_one] at h1; linarith
  set g : ι → ℝ := fun i => √(‖x i‖ * ‖y i‖) / ‖x i‖ with hg
  have gp : ∀ i, 0 < g i := fun i => div_pos (Real.sqrt_pos.mpr (by linarith [c1 i])) (xp i)
  have hD := auerbach_distortion hb hε J (fun i => l i * a i * ((g i)⁻¹ : ℝ)) (fun i => a i * ((g i)⁻¹ : ℝ))
  have hR0 : 0 ≤ (∑ i ∈ J, ε i) / 2 := by
    have := Finset.sum_nonneg fun i (_ : i ∈ J) => (show 0 ≤ ε i by linarith [hε i, c1 i])
    linarith
  have hR := one_le_rho hR0
  have e : ∀ (k : 𝕜) i, (k * ((g i)⁻¹ : ℝ)) • ((g i : ℝ) : 𝕜) • x i = k • x i := fun k i => by
    rw [smul_smul, mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ (gp i).ne']; simp
  have e1 : ∀ i, (l i * a i * ((g i)⁻¹ : ℝ)) • ((√(‖x i‖ * ‖y i‖) / ‖x i‖ : ℝ) : 𝕜) • x i = (l i * a i) • x i :=
    fun i => e _ i
  have e2 : ∀ i, (a i * ((g i)⁻¹ : ℝ)) • ((√(‖x i‖ * ‖y i‖) / ‖x i‖ : ℝ) : 𝕜) • x i = a i • x i :=
    fun i => e _ i
  simp only [e1, e2] at hD
  set A := √(∑ i ∈ J, ‖l i * a i * ((g i)⁻¹ : ℝ)‖ ^ 2)
  set B := √(∑ i ∈ J, ‖a i * (((g i)⁻¹ : ℝ) : 𝕜)‖ ^ 2) with hB
  have hAB : A ≤ B := by
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc, norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hl i)) 2
  by_cases hB0 : B = 0
  · have h1 : ∑ i ∈ J, ‖a i * (((g i)⁻¹ : ℝ) : 𝕜)‖ ^ 2 = 0 := by
      rwa [hB, Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => by positivity)] at hB0
    have h2 : ∀ i ∈ J, a i = 0 := fun i hi => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp h1 i hi
      have h3 : a i * (((g i)⁻¹ : ℝ) : 𝕜) = 0 := by simpa using this
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd (RCLike.ofReal_eq_zero.mp h) (inv_ne_zero (gp i).ne')
    have : ∑ i ∈ J, (l i * a i) • x i = 0 := Finset.sum_eq_zero fun i hi => by rw [h2 i hi]; simp
    rw [this, norm_zero]; positivity
  · have Bp : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
    refine le_of_mul_le_mul_right (hD.trans ?_) Bp
    exact mul_le_mul_of_nonneg_left hAB (by positivity)

/-- The rank one idempotents of a biorthogonal system in `H`. -/
noncomputable def rkH (x y : ι → H) (i : ι) : H →L[𝕜] H := (innerSL 𝕜 (y i)).smulRight (x i)

theorem rkH_family {x y : ι → H} (hb : ∀ i j, ⟪y i, x j⟫ = if i = j then 1 else 0) :
    IsFamily (rkH (𝕜 := 𝕜) x y) where
  ne i h0 := by
    have h1 : rkH (𝕜 := 𝕜) x y i (x i) = ⟪y i, x i⟫ • x i := rfl
    rw [hb, ite_eq_left rfl, one_smul, h0] at h1
    have h2 := hb i i
    rw [ite_eq_left rfl, ← h1] at h2
    simp at h2
  idem i := by
    ext1 z
    change ⟪y i, ⟪y i, z⟫ • x i⟫ • x i = ⟪y i, z⟫ • x i
    rw [inner_smul_right, hb, ite_eq_left rfl, mul_one]
  ann i j hij := by
    ext1 z
    change ⟪y i, ⟪y j, z⟫ • x j⟫ • x i = 0
    rw [inner_smul_right, hb, ite_eq_right hij, mul_zero, zero_smul]

theorem rkH_sum {x y : ι → H} (hb : ∀ i j, ⟪y i, x j⟫ = if i = j then 1 else 0) (S J : Finset ι)
    (a : ι → 𝕜) : (∑ i ∈ S, rkH (𝕜 := 𝕜) x y i) (∑ j ∈ J, a j • x j) = ∑ i ∈ J ∩ S, a i • x i := by
  rw [_root_.sum_apply]
  have : ∀ i, rkH (𝕜 := 𝕜) x y i (∑ j ∈ J, a j • x j) = if i ∈ J then a i • x i else 0 := fun i => by
    change ⟪y i, ∑ j ∈ J, a j • x j⟫ • x i = _
    rw [inner_sum]
    split_ifs with h
    · rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, hb, ite_eq_left rfl, mul_one]
      · intro j _ hj; rw [inner_smul_right, hb, ite_eq_right (Ne.symm hj), mul_zero]
      · intro h'; exact absurd h h'
    · rw [Finset.sum_eq_zero, zero_smul]
      intro j hj; rw [inner_smul_right, hb, ite_eq_right (fun e : i = j => h (e.symm ▸ hj)), mul_zero]
  simp only [this]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]

theorem rkH_norm (x y : ι → H) (i : ι) : ‖rkH (𝕜 := 𝕜) x y i‖ = ‖x i‖ * ‖y i‖ := by
  rw [rkH, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]

/-- Corollary 1.5(c): coordinate projections and signs, for `S ⊆ J`; the bound uses the smaller side. -/
theorem auerbach_sets [CompleteSpace H] {x y : ι → H} (hb : ∀ i j, ⟪y i, x j⟫ = if i = j then 1 else 0)
    {ε : ι → ℝ} (hε : ∀ i, ‖x i‖ * ‖y i‖ ≤ 1 + ε i) {J S : Finset ι} (hSJ : S ⊆ J) (a : ι → 𝕜) :
    ‖∑ i ∈ S, a i • x i‖ ≤ (1 + min (∑ i ∈ S, ε i) (∑ i ∈ J \ S, ε i)) * ‖∑ i ∈ J, a i • x i‖ ∧
    ‖(∑ i ∈ S, a i • x i) - ∑ i ∈ J \ S, a i • x i‖
      ≤ rho (min (∑ i ∈ S, ε i) (∑ i ∈ J \ S, ε i)) * ‖∑ i ∈ J, a i • x i‖ := by
  have hF := rkH_family hb
  have c1 : ∀ i, 1 ≤ ‖x i‖ * ‖y i‖ := fun i => by
    have h1 := norm_inner_le_norm (𝕜 := 𝕜) (y i) (x i)
    rw [hb, ite_eq_left rfl, norm_one] at h1; linarith
  have ε0 : ∀ i, 0 ≤ ε i := fun i => by linarith [hε i, c1 i]
  have hsplit : ∑ i ∈ J, a i • x i = (∑ i ∈ S, a i • x i) + ∑ i ∈ J \ S, a i • x i := by
    rw [add_comm, Finset.sum_sdiff hSJ]
  have gen : ∀ A ⊆ J, A.Nonempty →
      ‖∑ i ∈ A, a i • x i‖ ≤ (1 + ∑ i ∈ A, ε i) * ‖∑ i ∈ J, a i • x i‖ ∧
      ‖∑ i ∈ J \ A, a i • x i‖ ≤ (1 + ∑ i ∈ A, ε i) * ‖∑ i ∈ J, a i • x i‖ ∧
      ‖(∑ i ∈ A, a i • x i) - ∑ i ∈ J \ A, a i • x i‖ ≤ rho (∑ i ∈ A, ε i) * ‖∑ i ∈ J, a i • x i‖ := by
    intro A hA hne
    set P := ∑ i ∈ A, rkH (𝕜 := 𝕜) x y i with hP
    have P1 : P * P = P := hF.sum_idem A
    have P0 : P ≠ 0 := hF.sum_ne hne
    have hPn : ‖P‖ ≤ 1 + ∑ i ∈ A, ε i := by
      refine (hF.norm_sum_le hne).trans ?_
      have := Finset.sum_le_sum fun i (_ : i ∈ A) =>
        (show ‖rkH (𝕜 := 𝕜) x y i‖ - 1 ≤ ε i by rw [rkH_norm]; linarith [hε i])
      linarith
    have hs0 : 0 ≤ ∑ i ∈ A, ε i := Finset.sum_nonneg fun i _ => ε0 i
    have Pa : P (∑ j ∈ J, a j • x j) = ∑ i ∈ A, a i • x i := by
      rw [hP, rkH_sum hb, Finset.inter_eq_right.mpr hA]
    have sp : ∑ i ∈ J, a i • x i = (∑ i ∈ A, a i • x i) + ∑ i ∈ J \ A, a i • x i := by
      rw [add_comm, Finset.sum_sdiff hA]
    have Qa : (1 - P) (∑ j ∈ J, a j • x j) = ∑ i ∈ J \ A, a i • x i := by
      change (∑ j ∈ J, a j • x j) - P _ = _
      rw [Pa, sp]; abel
    refine ⟨?_, ?_, ?_⟩
    · rw [← Pa]
      exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_right hPn (norm_nonneg _))
    · rw [← Qa]
      refine ((1 - P).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      by_cases h1 : P = 1
      · rw [h1, sub_self, norm_zero]; linarith
      · rw [norm_compl P1 P0 h1]; exact hPn
    · have : (P - (1 - P)) (∑ j ∈ J, a j • x j) = (∑ i ∈ A, a i • x i) - ∑ i ∈ J \ A, a i • x i := by
        rw [← Pa, ← Qa]; rfl
      rw [← this]
      refine ((P - (1 - P)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (norm_refl_le P1 P0).trans (rho_mono (by linarith [one_le_norm P1 P0]) (by linarith))
  have hn := norm_nonneg (∑ i ∈ J, a i • x i)
  by_cases hS : S.Nonempty
  · by_cases hS' : (J \ S).Nonempty
    · obtain ⟨a1, a2, a3⟩ := gen S hSJ hS
      obtain ⟨b1, b2, b3⟩ := gen (J \ S) Finset.sdiff_subset hS'
      rw [Finset.sdiff_sdiff_eq_self hSJ] at b2 b3
      rcases min_choice (∑ i ∈ S, ε i) (∑ i ∈ J \ S, ε i) with h | h <;> rw [h]
      · exact ⟨a1, a3⟩
      · refine ⟨b2, ?_⟩
        rw [← norm_neg, neg_sub]; exact b3
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      have hs0 : 0 ≤ ∑ i ∈ S, ε i := Finset.sum_nonneg fun i _ => ε0 i
      rw [hsplit, hS']
      simp only [Finset.sum_empty, add_zero, sub_zero, min_eq_right hs0, rho_zero, one_mul, le_refl, and_self]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hs0 : 0 ≤ ∑ i ∈ J, ε i := Finset.sum_nonneg fun i _ => ε0 i
    subst hS
    simp only [Finset.sum_empty, Finset.sdiff_empty, zero_sub, norm_neg, norm_zero, min_eq_left hs0,
      rho_zero, add_zero, one_mul, le_refl, and_true]
    exact hn

/-- Corollary 1.5(d): optimality, by complete systems in `ℂ^ι`. -/
theorem auerbach_sharp {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι] {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i)
    (hp : ∀ i, ε i ≤ ∑ j ∈ univ.erase i, ε j) :
    ∃ x y : ι → EuclideanSpace ℂ ι, IsBiorth x y ∧ (∀ i, ‖x i‖ * ‖y i‖ = 1 + ε i) ∧
      ∃ (l : ι → ℂ) (a : ι → ℂ), (∀ i, ‖l i‖ = 1) ∧ ∑ i, a i • x i ≠ 0 ∧
        ‖∑ i, (l i * a i) • x i‖ = rho ((∑ i, ε i) / 2) * ‖∑ i, a i • x i‖ := by
  obtain ⟨ζ, h1, h2⟩ := polygon hε univ 0 le_rfl (Finset.sum_nonneg fun i _ => hε i)
    (fun i _ => by rw [zero_add]; exact hp i)
  obtain ⟨x, y, hb, hx, hy, z, hz, hzn⟩ := block (𝕜 := ℂ) hε h1 (by simpa using h2)
  have hxy : ∀ i, ‖x i‖ * ‖y i‖ = 1 + ε i := fun i => by
    have h3 : ‖y i‖ = ‖x i‖ := by
      rw [← abs_of_nonneg (norm_nonneg (y i)), ← abs_of_nonneg (norm_nonneg (x i))]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by rw [hx, hy])
    rw [h3, ← sq, hx]
  refine ⟨x, y, hb, hxy, fun i => (starRingEnd ℂ) (ζ i), fun i => inner ℂ (y i) z, fun i => by simp [h1], ?_, ?_⟩
  · rw [hb.complete]; exact hz
  · apply le_antisymm
    · exact auerbach_mult hb.biorth (fun i => (hxy i).le) univ (fun i => inner ℂ (y i) z)
        (fun i => (starRingEnd ℂ) (ζ i)) (fun i => by simp [h1])
    · rw [hb.complete]
      simpa only [smul_smul] using hzn

end auerbach

/-! ## 9. Remarks -/
section remarks
variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- An idempotent of norm at most `1` has orthogonal range and kernel. -/
theorem orth_of_norm_le_one {P : H →L[𝕜] H} (hP : P * P = P) (h1 : ‖P‖ ≤ 1) {u r : H} (hu : P u = u)
    (hr : P r = 0) : ⟪r, u⟫ = 0 := by
  have h2 : ∀ μ : 𝕜, ‖u‖ ^ 2 ≤ ‖u + μ • r‖ ^ 2 := fun μ => by
    have := P.le_opNorm (u + μ • r)
    rw [map_add, map_smul, hu, hr, smul_zero, add_zero] at this
    exact pow_le_pow_left₀ (norm_nonneg _)
      (this.trans (mul_le_of_le_one_left (norm_nonneg _) h1)) 2
  by_cases hr0 : r = 0
  · rw [hr0]; simp
  have rp : 0 < ‖r‖ ^ 2 := by have := norm_pos_iff.mpr hr0; positivity
  set c := ⟪r, u⟫ with hc
  have h3 := h2 (((-(‖r‖ ^ 2)⁻¹ : ℝ) : 𝕜) * c)
  rw [norm_add_sq (𝕜 := 𝕜), inner_smul_right, ← inner_conj_symm u r, ← hc, mul_assoc, RCLike.mul_conj,
    norm_smul, norm_mul, RCLike.norm_ofReal, RCLike.re_ofReal_mul, mul_pow, mul_pow, sq_abs] at h3
  have h4 : RCLike.re (((‖c‖ : ℝ) : 𝕜) ^ 2) = ‖c‖ ^ 2 := by norm_cast
  rw [h4] at h3
  have h5 : (-(‖r‖ ^ 2)⁻¹) ^ 2 * ‖c‖ ^ 2 * ‖r‖ ^ 2 = (‖r‖ ^ 2)⁻¹ * ‖c‖ ^ 2 := by field_simp
  rw [h5] at h3
  have h6 : (‖r‖ ^ 2)⁻¹ * ‖c‖ ^ 2 ≤ 0 := by linarith
  have h7 : 0 < (‖r‖ ^ 2)⁻¹ := inv_pos.mpr rp
  have h8 : ‖c‖ ^ 2 ≤ 0 := by
    by_contra h; push Not at h; linarith [mul_pos h7 h]
  have : ‖c‖ = 0 := by nlinarith [norm_nonneg c, sq_nonneg ‖c‖, pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h8 (sq_nonneg _))]
  exact norm_eq_zero.mp this

/-- Proposition 5.1: for four members, `‖P₀ + P₂‖ = ‖P₀ + P₃‖ = 1` forces `‖P₀‖ = 1`. -/
theorem four [CompleteSpace H] {P : Fin 4 → H →L[𝕜] H} (h : IsSystem P) (h1 : ‖P 0 + P 2‖ ≤ 1)
    (h2 : ‖P 0 + P 3‖ ≤ 1) : ‖P 0‖ = 1 := by
  apply le_antisymm _ (one_le_norm (h.idem 0) (h.ne 0))
  have app : ∀ i j x, i ≠ j → P i (P j x) = 0 := fun i j x hij => by
    simpa using congrArg (fun T : H →L[𝕜] H => T x) (h.ann i j hij)
  have i1 : (P 0 + P 2) * (P 0 + P 2) = P 0 + P 2 := by
    have := h.sum_idem {0, 2}; simpa using this
  have i2 : (P 0 + P 3) * (P 0 + P 3) = P 0 + P 3 := by
    have := h.sum_idem {0, 3}; simpa using this
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  set u := P 0 x with hu
  have u0 : P 0 u = u := app_idem (h.idem 0) x
  have ur : ∀ r, P 0 r = 0 → ⟪r, u⟫ = 0 := by
    intro r hr
    have hsum : r = (P 1 r + P 3 r) + P 2 r := by
      have h4 := congrArg (fun T : H →L[𝕜] H => T r) h.sum_one
      simp only [Fin.sum_univ_four] at h4
      have h5 : P 0 r + P 1 r + P 2 r + P 3 r = r := h4
      rw [hr, zero_add] at h5
      rw [add_right_comm]; exact h5.symm
    have o1 : ⟪P 1 r + P 3 r, u⟫ = 0 := by
      apply orth_of_norm_le_one i1 h1
      · change P 0 u + P 2 u = u
        rw [u0, hu, app 2 0 x (by decide), add_zero]
      · change P 0 _ + P 2 _ = 0
        rw [map_add, map_add, app 0 1 r (by decide), app 0 3 r (by decide), app 2 1 r (by decide),
          app 2 3 r (by decide)]; simp
    have o2 : ⟪P 2 r, u⟫ = 0 := by
      apply orth_of_norm_le_one i2 h2
      · change P 0 u + P 3 u = u
        rw [u0, hu, app 3 0 x (by decide), add_zero]
      · change P 0 _ + P 3 _ = 0
        rw [app 0 2 r (by decide), app 3 2 r (by decide), add_zero]
    rw [hsum, inner_add_left, o1, o2, add_zero]
  have hr : P 0 (x - u) = 0 := by rw [map_sub, u0, ← hu, sub_self]
  have hx : ‖x‖ ^ 2 = ‖x - u‖ ^ 2 + ‖u‖ ^ 2 := by
    conv_lhs => rw [← sub_add_cancel x u]
    rw [norm_add_sq (𝕜 := 𝕜), ur _ hr]; simp
  rw [one_mul]
  exact sqle (by nlinarith [sq_nonneg ‖x - u‖]) (norm_nonneg _)

/-- Remark 5.2: the norm `max(|a|,|b|,|c|,|a+b+c|)` on `ℝ³`. -/
noncomputable def N (a b c : ℝ) : ℝ := max (max |a| |b|) (max |c| |a + b + c|)

/-- The coordinate idempotents have norm `1` for `N`, but `P + Q` has norm at least `2`. -/
theorem banach_example : (∀ a b c, N a 0 0 ≤ N a b c) ∧ (∀ a b c, N 0 b 0 ≤ N a b c) ∧
    N 1 1 (-1) = 1 ∧ N 1 1 0 = 2 := by
  refine ⟨fun a b c => ?_, fun a b c => ?_, ?_, ?_⟩
  · have : N a 0 0 = |a| := by simp [N]
    rw [this]; exact (le_max_left _ _).trans (le_max_left _ _)
  · have : N 0 b 0 = |b| := by simp [N]
    rw [this]; exact (le_max_right _ _).trans (le_max_left _ _)
  · norm_num [N]
  · norm_num [N]

end remarks
end SumIdem

#print axioms SumIdem.norm_add_le_sub_one
#print axioms SumIdem.key
#print axioms SumIdem.IsFamily.norm_sum_le
#print axioms SumIdem.IsSystem.norm_sum_le_min
#print axioms SumIdem.norm_compl
#print axioms SumIdem.norm_refl_le
#print axioms SumIdem.distortion
#print axioms SumIdem.range_iff
#print axioms SumIdem.range_nec
#print axioms SumIdem.range_suff
#print axioms SumIdem.range_nonempty
#print axioms SumIdem.IsSystem.norm_mult_le'
#print axioms SumIdem.IsSystem.norm_real_mult_le
#print axioms SumIdem.complex_sharp
#print axioms SumIdem.complex_sharp'
#print axioms SumIdem.real_best
#print axioms SumIdem.uniform_le
#print axioms SumIdem.uniform_sharp_real
#print axioms SumIdem.uniform_sharp_complex
#print axioms SumIdem.block
#print axioms SumIdem.block_system
#print axioms SumIdem.block_sign
#print axioms SumIdem.polygon
#print axioms SumIdem.auerbach_distortion
#print axioms SumIdem.auerbach_mult
#print axioms SumIdem.auerbach_sets
#print axioms SumIdem.auerbach_sharp
#print axioms SumIdem.orth_of_norm_le_one
#print axioms SumIdem.four
#print axioms SumIdem.banach_example
#print axioms SumIdem.rho_add_inv

