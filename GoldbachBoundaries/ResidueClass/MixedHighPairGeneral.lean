module

public import GoldbachBoundaries.ResidueClass.MixedHighPair

/-! # Two high contributions with logarithmic separation -/

@[expose] public noncomputable section

open Complex ComplexConjugate
open GoldbachBoundaries.Phi2Proof (bKer)

namespace GoldbachBoundaries.ResidueClass

/-- Logarithmic bounds on the ratio of coefficient norms and on the reciprocal
of their nonzero relative sine suffice to prevent cancellation at high heights. -/
theorem bKer_two_terms_ne_zero_of_log_bounds (n m : ℕ) {Y K C : ℝ}
    (hY : 0 < Y) (hK : 0 < K) :
    ∃ U : ℝ, 2 * Y ≤ U ∧ 4 ≤ U ∧
      ∀ {τ u v : ℝ}, τ ≠ 0 → |τ| ≤ Y → U ≤ u → u < v →
      ∀ {d e : ℂ}, d ≠ 0 → e ≠ 0 →
      ‖e‖ ≤ (K * Real.log (v + 4) ^ n) * ‖d‖ →
      ((d * conj e).im ≠ 0 →
        1 ≤ (C * Real.log (v + 4) ^ m) * (|(d * conj e).im| / (‖d‖ * ‖e‖))) →
      d * bKer τ u + e * bKer τ v ≠ 0 := by
  let J := max 1 C
  have hJ : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  have hJc : C ≤ J := le_max_right _ _
  obtain ⟨V, hV, hgap⟩ := eventually_gap_mul_log_pow_lt n m
    (K := 2 * K) (c := 1 / (16 * Y * J)) (by positivity) (by positivity)
  refine ⟨max V (2 * Y), le_max_right _ _, hV.trans (le_max_left _ _), ?_⟩
  intro τ u v hτ hwindow hU huv d e hd he hcoeff hsep hcancel
  have huV : V ≤ u := (le_max_left _ _).trans hU
  have huY : 2 * Y ≤ u := (le_max_right _ _).trans hU
  have hu : 0 < u := by linarith
  have huτ : 0 ≤ u + τ := by linarith [(abs_le.mp hwindow).1]
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hnorm : ‖d‖ * ‖bKer τ u‖ = ‖e‖ * ‖bKer τ v‖ := by
    simpa only [norm_neg, norm_mul] using congrArg norm (eq_neg_of_add_eq_zero_left hcancel)
  have hwu := norm_pos_iff.mpr (bKer_ne_zero τ u)
  have hwv := norm_pos_iff.mpr (bKer_ne_zero τ v)
  have hRatio : ‖d‖ = ‖e‖ * (‖bKer τ v‖ / ‖bKer τ u‖) := by
    rw [← mul_div_assoc, ← hnorm, mul_div_cancel_right₀ _ hwu.ne']
  have hv₄ : 4 ≤ v := hV.trans (huV.trans huv.le)
  have hlog : 1 ≤ Real.log (v + 4) := by
    have hExpOne : Real.exp 1 < 8 := by linarith [Real.exp_one_lt_three]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hlog₀ : 0 ≤ Real.log (v + 4) := zero_le_one.trans hlog
  have hExp : Real.exp (Real.pi * (v - u)) ≤ (2 * K) * Real.log (v + 4) ^ n := by
    have hR := norm_bKer_ratio_le_of_opposite_sign hu.le huτ huv.le
    have hBound : ‖d‖ ≤ ((K * Real.log (v + 4) ^ n) *
        (2 * Real.exp (-(Real.pi * (v - u))))) * ‖d‖ := by
      rw [mul_right_comm]
      exact hRatio.trans_le (mul_le_mul hcoeff hR (div_nonneg hwv.le hwu.le) (by positivity))
    have hBd : 1 ≤ (K * Real.log (v + 4) ^ n) *
        (2 * Real.exp (-(Real.pi * (v - u)))) :=
      (mul_le_mul_iff_of_pos_right hdpos).mp (by simpa only [one_mul] using hBound)
    rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
      one_mul] at hBd
    nlinarith only [hBd]
  obtain ⟨hvu, hsmall⟩ := hgap u v huV huv.le hExp
  have hTiny : 16 * Y * (v - u) / u * (J * Real.log (v + 4) ^ m) < 1 := by
    have hm := mul_lt_mul_of_pos_left hsmall (show 0 < 16 * Y * J by positivity)
    have hOne : 16 * Y * J * (1 / (16 * Y * J)) = 1 := by field_simp
    rw [hOne] at hm
    convert hm using 1 <;> ring
  have hJL : 1 ≤ J * Real.log (v + 4) ^ m :=
    (le_max_left 1 C).trans (le_mul_of_one_le_right hJ.le (one_le_pow₀ hlog))
  have hSmall : 16 * Y * (v - u) / u ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) hJL).trans hTiny.le
  let z := bKer τ v / bKer τ u
  obtain ⟨hzI, hzB⟩ := normalized_im_bKer_ratio_le_gap hτ hwindow hu huY huv hvu hSmall
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr (div_ne_zero (bKer_ne_zero τ v) (bKer_ne_zero τ u))
  have hzIm : z.im ≠ 0 := by
    intro h
    simp [z, h] at hzI
  have him : (d * conj e).im = -(‖e‖ ^ 2) * z.im := by
    have hdEq : d = -(e * z) := by
      rw [show -(e * z) = -(e * bKer τ v) / bKer τ u by unfold z; ring]
      exact (eq_div_iff (bKer_ne_zero τ u)).mpr (eq_neg_of_add_eq_zero_left hcancel)
    rw [hdEq, neg_mul, mul_comm e, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.neg_im, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    ring
  have hne : (d * conj e).im ≠ 0 := by
    rw [him]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hepos.ne')) hzIm
  have hzEq : ‖e‖ * ‖z‖ = ‖d‖ := by simpa [z, norm_div] using hRatio.symm
  have hRewrite : |(d * conj e).im| / (‖d‖ * ‖e‖) = |z.im / ‖z‖| := by
    rw [him, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_div, abs_of_pos hz₀, ← hzEq]
    field_simp
  have hLower := hsep hne
  rw [hRewrite] at hLower
  have hUpper : C * Real.log (v + 4) ^ m * |z.im / ‖z‖| < 1 := by
    calc
      _ ≤ (J * Real.log (v + 4) ^ m) * |z.im / ‖z‖| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJc (by positivity)) (abs_nonneg _)
      _ ≤ (J * Real.log (v + 4) ^ m) * (16 * Y * (v - u) / u) :=
        mul_le_mul_of_nonneg_left hzB (by positivity)
      _ < 1 := by simpa only [mul_comm] using hTiny
  exact (not_lt_of_ge hLower) hUpper

end GoldbachBoundaries.ResidueClass
