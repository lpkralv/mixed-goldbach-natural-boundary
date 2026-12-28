module
public import Batteries.Tactic.OpenPrivate
import all GoldbachBoundaries.Phi2.Fill.bKer_cone

public import GoldbachBoundaries.Phi2.Fill.norm_bKer_le
public import GoldbachBoundaries.Phi2.Fill.bKer_cone

/-! # Gamma modulus comparison for opposite-sign pairs -/

open Complex Filter Topology Set ComplexConjugate

public section

namespace GoldbachBoundaries.ResidueClass

open Phi2Proof
open private cone_factors sum_c_div_sq_le factor_eq arg_prod_range GammaSeq_ratio re_half_add re_half_sub from GoldbachBoundaries.Phi2.Fill.bKer_cone

/-- Swapping the two positive heights in the modulus formula replaces the
frequency by its negative. -/
private theorem norm_bKer_neg_shift (τ u : ℝ) :
    ‖bKer (-τ) (u + τ)‖ = ‖bKer τ u‖ := by
  rw [norm_bKer, norm_bKer, add_neg_cancel_right, mul_comm]

/-- Gamma product decay holds for either sign of the sum, as long as the two
magnitudes of the lower pair are nonnegative. -/
theorem norm_bKer_le_of_opposite_sign {τ u v : ℝ}
    (hu : 0 ≤ u) (hshift : 0 ≤ u + τ) (huv : u ≤ v) :
    ‖bKer τ v‖ ≤ 2 * Real.exp (-(Real.pi * (v - u))) * ‖bKer τ u‖ := by
  rcases le_total 0 τ with hτ | hτ
  · exact norm_bKer_le hτ hu huv
  · have h := norm_bKer_le (τ := -τ) (u₀ := u + τ) (u := v + τ)
        (neg_nonneg.mpr hτ) hshift (by linarith)
    rwa [norm_bKer_neg_shift, norm_bKer_neg_shift, add_sub_add_right_eq_sub] at h

/-- The same decay estimate for the ratio of the actual Gamma moduli. -/
theorem norm_bKer_ratio_le_of_opposite_sign {τ u v : ℝ}
    (hu : 0 ≤ u) (hshift : 0 ≤ u + τ) (huv : u ≤ v) :
    ‖bKer τ v‖ / ‖bKer τ u‖ ≤ 2 * Real.exp (-(Real.pi * (v - u))) := by
  have hpos : 0 < ‖bKer τ u‖ := by
    rw [norm_bKer]
    positivity [Real.pi_pos, Real.cosh_pos (Real.pi * u), Real.cosh_pos (Real.pi * (u + τ))]
  exact (div_le_iff₀ hpos).mpr (norm_bKer_le_of_opposite_sign hu hshift huv)

/-- The Euler factors give a strict angle bound: the first factor supplies a
positive angle and the sum of the upper bounds converges. -/
theorem arg_bKer_ratio_pos_and_le {τ u v : ℝ}
    (hτ : 0 < τ) (hu : 0 < u) (huv : u < v)
    (hsmall : 2 * τ * (v * (v + τ) - u * (u + τ)) / (u * (u + τ)) ≤ 1) :
    0 < arg (bKer τ v / bKer τ u) ∧
      arg (bKer τ v / bKer τ u) ≤
        2 * τ * (v * (v + τ) - u * (u + τ)) / (u * (u + τ)) := by
  set s := u * (u + τ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hv : 0 < v := hu.trans huv
  set d := v * (v + τ) - s
  have hd : 0 < d := by dsimp [d, s]; nlinarith
  let F : ℕ → ℂ := fun j =>
    ((1 / 2 + ((u + τ : ℝ) : ℂ) * I + j) * ((1 / 2 - (u : ℂ) * I) + j)) /
    ((1 / 2 + ((v + τ : ℝ) : ℂ) * I + j) * ((1 / 2 - (v : ℂ) * I) + j))
  have hFj : ∀ j, F j ≠ 0 ∧ 0 ≤ arg (F j) ∧ arg (F j) ≤ τ * d *
      (((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + s) ^ 2) :=
    fun j => cone_factors hτ hu huv.le j
  have hsum (n : ℕ) : ∑ j ∈ Finset.range n, arg (F j) ≤ 2 * τ * d / s := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, τ * d *
          (((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + s) ^ 2) :=
        Finset.sum_le_sum (fun j _ => (hFj j).2.2)
      _ ≤ τ * d * (2 / s) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((sum_c_div_sq_le hs n).trans (sub_le_self _ (by positivity))) (by positivity)
      _ = _ := by ring
  have hpos0 : 0 < arg (F 0) := by
    have him : 0 < (F 0).im := by
      dsimp only [F]
      rw [factor_eq, factor_eq, Complex.div_im]
      simp only [Nat.cast_zero, zero_add, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, zero_add, mul_one, add_zero]
      rw [← sub_div]
      apply div_pos
      · dsimp [d, s] at hd
        nlinarith [mul_pos hτ hd]
      · exact normSq_pos.mpr (fun h => by
          have := congrArg Complex.im h
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add, Complex.zero_im] at this
          linarith)
    have hnn := (hFj 0).2.1
    by_contra h
    have he : arg (F 0) = 0 := le_antisymm (le_of_not_gt h) hnn
    have hsin := Complex.sin_arg (F 0)
    rw [he, Real.sin_zero] at hsin
    exact (div_pos him (norm_pos_iff.mpr (hFj 0).1)).ne' hsin.symm
  have harg (n : ℕ) : (∏ j ∈ Finset.range (n + 1), F j) ≠ 0 ∧
      arg (∏ j ∈ Finset.range (n + 1), F j) = ∑ j ∈ Finset.range (n + 1), arg (F j) := by
    apply arg_prod_range (fun j => (hFj j).1) (fun j => (hFj j).2.1)
    exact (hsum _).trans (hsmall.trans (by linarith [Real.pi_gt_three]))
  have hlow (n : ℕ) : arg (F 0) ≤ arg (∏ j ∈ Finset.range (n + 1), F j) := by
    rw [(harg n).2]
    exact Finset.single_le_sum (fun j _ => (hFj j).2.1) (by simp)
  have hhigh (n : ℕ) : arg (∏ j ∈ Finset.range (n + 1), F j) ≤ 2 * τ * d / s :=
    (le_of_eq (harg n).2).trans (hsum _)
  have hre₁ (x : ℝ) : 0 < (1 / 2 + (x : ℂ) * I).re := by simp
  have hre₂ (x : ℝ) : 0 < (1 / 2 - (x : ℂ) * I).re := by simp
  have hne (x : ℝ) : bKer τ x ≠ 0 :=
    mul_ne_zero (Gamma_ne_zero_of_re_pos (hre₁ _)) (Gamma_ne_zero_of_re_pos (hre₂ _))
  have hl : Tendsto (fun n => ∏ j ∈ Finset.range (n + 1), F j) atTop
      (𝓝 (bKer τ v / bKer τ u)) := by
    apply Tendsto.congr' _ (((GammaSeq_tendsto_Gamma _).mul (GammaSeq_tendsto_Gamma _)).div
      ((GammaSeq_tendsto_Gamma _).mul (GammaSeq_tendsto_Gamma _)) (hne u))
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hEq : (1 / 2 + ((v + τ : ℝ) : ℂ) * I) + (1 / 2 - (v : ℂ) * I) =
        (1 / 2 + ((u + τ : ℝ) : ℂ) * I) + (1 / 2 - (u : ℂ) * I) := by push_cast; ring
    exact GammaSeq_ratio hEq (hre₁ _) (hre₂ _) (hre₁ _) (hre₂ _) hn
  have hclosed : IsClosed {z : ℂ | ‖z‖ ≤ 2 * z.re} :=
    isClosed_le continuous_norm (continuous_const.mul Complex.continuous_re)
  have hlimit := hclosed.mem_of_tendsto hl (Eventually.of_forall fun n => by
    let z := ∏ j ∈ Finset.range (n + 1), F j
    have hz := (harg n).1
    change ‖z‖ ≤ 2 * z.re
    have hcos := Complex.cos_arg hz
    have hAng : arg z ≤ Real.pi / 3 := by linarith [hhigh n, hsmall, Real.pi_gt_three]
    have hcos' : 1 / 2 ≤ Real.cos (arg z) := by
      have hh := Real.cos_le_cos_of_nonneg_of_le_pi (hpos0.le.trans (hlow n))
        (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) hAng
      rwa [Real.cos_pi_div_three] at hh
    rw [hcos, le_div_iff₀ (norm_pos_iff.mpr hz)] at hcos'
    linarith)
  have hRe : 0 < (bKer τ v / bKer τ u).re := by
    change ‖bKer τ v / bKer τ u‖ ≤ 2 * (bKer τ v / bKer τ u).re at hlimit
    linarith [norm_pos_iff.mpr (div_ne_zero (hne v) (hne u))]
  have hcont := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hRe))).tendsto
  have hlim := hcont.comp hl
  have hLower := ge_of_tendsto hlim (Eventually.of_forall hlow)
  have hUpper := le_of_tendsto' hlim (fun n => hhigh n)
  exact ⟨hpos0.trans_le hLower, hUpper⟩

/-- Reversing the sign of the sum and swapping the two heights conjugates the
Gamma product. -/
theorem bKer_neg_shift (τ u : ℝ) :
    bKer (-τ) (u + τ) = conj (bKer τ u) := by
  rw [bKer, bKer, add_neg_cancel_right, map_mul, ← Gamma_conj, ← Gamma_conj]
  rw [show conj (1 / 2 + ((u + τ : ℝ) : ℂ) * I) =
      1 / 2 - ((u + τ : ℝ) : ℂ) * I by simp [sub_eq_add_neg, Complex.conj_ofNat],
    show conj (1 / 2 - (u : ℂ) * I) = 1 / 2 + (u : ℂ) * I by simp [Complex.conj_ofNat]]
  exact mul_comm _ _

/-- Strict control of the sine of the relative phase for either sign of the
sum. The small-angle bound rules out wrapping modulo pi. -/
theorem normalized_im_bKer_ratio_bounds {τ u v : ℝ}
    (hτ : τ ≠ 0) (hu : 0 < u) (hshift : 0 < u + τ) (huv : u < v)
    (hsmall : 2 * |τ| * (v * (v + τ) - u * (u + τ)) / (u * (u + τ)) ≤ 1) :
    let z := bKer τ v / bKer τ u
    0 < |z.im / ‖z‖| ∧
      |z.im / ‖z‖| ≤ 2 * |τ| * (v * (v + τ) - u * (u + τ)) / (u * (u + τ)) := by
  have positive_case {σ x y : ℝ} (hσ : 0 < σ) (hx : 0 < x) (hxy : x < y)
      (hbound : 2 * σ * (y * (y + σ) - x * (x + σ)) / (x * (x + σ)) ≤ 1) :
      let w := bKer σ y / bKer σ x
      0 < |w.im / ‖w‖| ∧
        |w.im / ‖w‖| ≤ 2 * σ * (y * (y + σ) - x * (x + σ)) / (x * (x + σ)) := by
    dsimp only
    obtain ⟨hlo, hhi⟩ := arg_bKer_ratio_pos_and_le hσ hx hxy hbound
    rw [← Complex.sin_arg]
    exact ⟨abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi hlo
        (by linarith [Real.pi_gt_three])).ne',
      Real.abs_sin_le_abs.trans (by rwa [abs_of_pos hlo])⟩
  rcases lt_or_gt_of_ne hτ with hneg | hpos
  · have hc := positive_case (σ := -τ) (x := u + τ) (y := v + τ)
        (neg_pos.mpr hneg) hshift (by linarith) (by
          rw [add_neg_cancel_right, add_neg_cancel_right, mul_comm (v + τ),
            mul_comm (u + τ)]
          simpa only [abs_of_neg hneg] using hsmall)
    dsimp only at hc ⊢
    rw [bKer_neg_shift, bKer_neg_shift, ← map_div₀, Complex.conj_im, Complex.norm_conj,
      neg_div, abs_neg, add_neg_cancel_right, add_neg_cancel_right, mul_comm (v + τ),
      mul_comm (u + τ)] at hc
    simpa only [abs_of_neg hneg] using hc
  · simpa only [abs_of_pos hpos] using positive_case hpos hu huv
      (by simpa only [abs_of_pos hpos] using hsmall)

/-- Uniform relative phase control when the two heights are comparable. -/
theorem normalized_im_bKer_ratio_le_gap {Y τ u v : ℝ}
    (hτ : τ ≠ 0) (hWindow : |τ| ≤ Y) (hu : 0 < u) (huY : 2 * Y ≤ u)
    (huv : u < v) (hv : v ≤ 2 * u)
    (hsmall : 16 * Y * (v - u) / u ≤ 1) :
    let z := bKer τ v / bKer τ u
    0 < |z.im / ‖z‖| ∧ |z.im / ‖z‖| ≤ 16 * Y * (v - u) / u := by
  have hy : 0 ≤ Y := (abs_nonneg τ).trans hWindow
  have hshift : 0 < u + τ := by linarith [neg_abs_le τ]
  have hDiff : 0 ≤ v * (v + τ) - u * (u + τ) := by
    have he : v * (v + τ) - u * (u + τ) = (v - u) * (v + u + τ) := by ring
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr huv.le) (by linarith)
  have hGap : v * (v + τ) - u * (u + τ) ≤ (v - u) * (4 * u) := by
    have he : v * (v + τ) - u * (u + τ) = (v - u) * (v + u + τ) := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self τ]) (sub_nonneg.mpr huv.le)
  have hBound : 2 * |τ| * (v * (v + τ) - u * (u + τ)) / (u * (u + τ)) ≤
      16 * Y * (v - u) / u := by
    rw [div_le_div_iff₀ (mul_pos hu hshift) hu]
    have hn : 2 * |τ| * (v * (v + τ) - u * (u + τ)) ≤ 8 * Y * (v - u) * u := by
      calc
        _ ≤ (2 * Y) * ((v - u) * (4 * u)) :=
          mul_le_mul (by linarith) hGap hDiff (by positivity)
        _ = _ := by ring
    have hd : 8 * Y * (v - u) * u ≤ 16 * Y * (v - u) * (u + τ) := by
      have hh : u ≤ 2 * (u + τ) := by linarith [neg_abs_le τ]
      calc
        _ ≤ (8 * Y * (v - u)) * (2 * (u + τ)) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by ring
    calc
      _ ≤ (16 * Y * (v - u) * (u + τ)) * u :=
        mul_le_mul_of_nonneg_right (hn.trans hd) hu.le
      _ = _ := by ring
  obtain ⟨hlo, hhi⟩ := normalized_im_bKer_ratio_bounds hτ hu hshift huv (hBound.trans hsmall)
  exact ⟨hlo, hhi.trans hBound⟩

end GoldbachBoundaries.ResidueClass
