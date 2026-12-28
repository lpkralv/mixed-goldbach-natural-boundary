module

public import GoldbachBoundaries.ResidueClass.MixedGamma
public import GoldbachBoundaries.ResidueClass.MixedHeight
public import GoldbachBoundaries.ResidueClass.MixedTwoPair

/-! # Two high Gaussian-integer contributions at a shared boundary frequency -/

@[expose] public noncomputable section

open Complex ComplexConjugate
open GoldbachBoundaries.Phi2Proof (bKer)

namespace GoldbachBoundaries.ResidueClass

theorem bKer_ne_zero (τ u : ℝ) : bKer τ u ≠ 0 := by
  unfold bKer
  exact mul_ne_zero (Gamma_ne_zero_of_re_pos (by norm_num))
    (Gamma_ne_zero_of_re_pos (by norm_num))

/-- Two nonzero Gaussian-integer contributions with logarithmically bounded
coefficients cannot cancel at distinct sufficiently high heights. -/
theorem gaussian_bKer_two_terms_ne_zero {Y K : ℝ} (hY : 0 < Y) (hK : 0 < K) :
    ∃ U : ℝ, 2 * Y ≤ U ∧ 4 ≤ U ∧
      ∀ {τ u v : ℝ}, τ ≠ 0 → |τ| ≤ Y → U ≤ u → u < v →
      ∀ {d e : GaussianInt}, d ≠ 0 → e ≠ 0 →
      1 ≤ ‖(d : ℂ)‖ →
      ‖(d : ℂ)‖ ≤ K * Real.log (u + 4) ^ 2 →
      ‖(e : ℂ)‖ ≤ K * Real.log (v + 4) ^ 2 →
      (d : ℂ) * bKer τ u + (e : ℂ) * bKer τ v ≠ 0 := by
  let J := max 1 (K ^ 2)
  have hJ : 0 < J := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : 0 < 1 / (16 * Y * J) := by positivity
  obtain ⟨V, hV, hgap⟩ := eventually_gap_mul_log_pow_lt 2 4
    (K := 2 * K) (c := 1 / (16 * Y * J)) (by positivity) hc
  refine ⟨max V (2 * Y), le_max_right _ _, hV.trans (le_max_left _ _), ?_⟩
  intro τ u v hτ hwindow hU huv d e hd he hd₁ hdB heB hcancel
  have huV : V ≤ u := (le_max_left _ _).trans hU
  have huY : 2 * Y ≤ u := (le_max_right _ _).trans hU
  have hu : 0 < u := by linarith
  have huτ : 0 ≤ u + τ := by linarith [(abs_le.mp hwindow).1]
  have hnorm : ‖(d : ℂ)‖ * ‖bKer τ u‖ = ‖(e : ℂ)‖ * ‖bKer τ v‖ := by
    simpa only [norm_neg, norm_mul] using congrArg norm (eq_neg_of_add_eq_zero_left hcancel)
  have hwu := norm_pos_iff.mpr (bKer_ne_zero τ u)
  have hwv := norm_pos_iff.mpr (bKer_ne_zero τ v)
  have hRatio : ‖(d : ℂ)‖ = ‖(e : ℂ)‖ * (‖bKer τ v‖ / ‖bKer τ u‖) := by
    rw [← mul_div_assoc, ← hnorm, mul_div_cancel_right₀ _ hwu.ne']
  have hExp : Real.exp (Real.pi * (v - u)) ≤ (2 * K) * Real.log (v + 4) ^ 2 := by
    have hR := norm_bKer_ratio_le_of_opposite_sign hu.le huτ huv.le
    have hBd : 1 ≤ (K * Real.log (v + 4) ^ 2) * (2 * Real.exp (-(Real.pi * (v - u)))) := by
      exact hd₁.trans (hRatio.trans_le (mul_le_mul heB hR (div_nonneg hwv.le hwu.le)
        (by positivity)))
    rw [Real.exp_neg] at hBd
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at hBd
    nlinarith only [hBd]
  obtain ⟨hvu, hsmall⟩ := hgap u v huV huv.le hExp
  have hv₄ : 4 ≤ v := hV.trans (huV.trans huv.le)
  have hlog : 1 ≤ Real.log (v + 4) := by
    have hExpOne : Real.exp 1 < 8 := by linarith [Real.exp_one_lt_three]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hProd : ‖(d : ℂ)‖ * ‖(e : ℂ)‖ ≤ J * Real.log (v + 4) ^ 4 := by
    have hlogu : Real.log (u + 4) ≤ Real.log (v + 4) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogu₀ : 0 ≤ Real.log (u + 4) := Real.log_nonneg (by linarith)
    have hdB' : ‖(d : ℂ)‖ ≤ K * Real.log (v + 4) ^ 2 := hdB.trans (by gcongr)
    calc
      _ ≤ (K * Real.log (v + 4) ^ 2) * (K * Real.log (v + 4) ^ 2) :=
        mul_le_mul hdB' heB (norm_nonneg _) (by positivity)
      _ = K ^ 2 * Real.log (v + 4) ^ 4 := by ring
      _ ≤ J * Real.log (v + 4) ^ 4 := by gcongr; exact le_max_right _ _
  have hTiny : 16 * Y * (v - u) / u * (J * Real.log (v + 4) ^ 4) < 1 := by
    have hm := mul_lt_mul_of_pos_left hsmall (show 0 < 16 * Y * J by positivity)
    have hOne : 16 * Y * J * (1 / (16 * Y * J)) = 1 := by field_simp
    rw [hOne] at hm
    convert hm using 1
    ring
  have hJL : 1 ≤ J * Real.log (v + 4) ^ 4 := by
    exact (le_max_left 1 (K ^ 2)).trans (le_mul_of_one_le_right hJ.le (one_le_pow₀ hlog))
  have hSmall : 16 * Y * (v - u) / u ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) hJL).trans hTiny.le
  let z := bKer τ v / bKer τ u
  obtain ⟨hzI, hzB⟩ := normalized_im_bKer_ratio_le_gap hτ hwindow hu huY huv hvu hSmall
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr (div_ne_zero (bKer_ne_zero τ v) (bKer_ne_zero τ u))
  have hzIm : z.im ≠ 0 := by
    intro h
    simp [z, h] at hzI
  have heNorm : ((d : ℂ) * conj (e : ℂ)).im =
      -(‖(e : ℂ)‖ ^ 2) * z.im := by
    have hdEq : (d : ℂ) = -((e : ℂ) * z) := by
      rw [show (-(↑e * z) : ℂ) = (-(↑e * bKer τ v)) / bKer τ u by unfold z; ring]
      exact (eq_div_iff (bKer_ne_zero τ u)).mpr (eq_neg_of_add_eq_zero_left hcancel)
    rw [hdEq, neg_mul, mul_comm (e : ℂ), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.neg_im, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    ring
  have hne : ((d : ℂ) * conj (e : ℂ)).im ≠ 0 := by
    rw [heNorm]
    have he₀ : (e : ℂ) ≠ 0 := fun h ↦ he (GaussianInt.toComplex_eq_zero.mp h)
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr he₀))) hzIm
  have hInteger := one_le_abs_im_of_gaussian_product hne
  have hzEq : ‖(e : ℂ)‖ * ‖z‖ = ‖(d : ℂ)‖ := by simpa [z, norm_div] using hRatio.symm
  have hRewrite : |((d : ℂ) * conj (e : ℂ)).im| =
      (‖(d : ℂ)‖ * ‖(e : ℂ)‖) * |z.im / ‖z‖| := by
    rw [heNorm, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_div, abs_of_pos hz₀, ← hzEq]
    field_simp
  rw [hRewrite] at hInteger
  exact (not_lt_of_ge hInteger) ((mul_le_mul hProd hzB (abs_nonneg _) (by positivity)).trans_lt
    (by simpa only [mul_comm] using hTiny))

end GoldbachBoundaries.ResidueClass
