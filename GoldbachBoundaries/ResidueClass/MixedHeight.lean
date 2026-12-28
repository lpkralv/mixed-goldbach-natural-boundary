module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Height bounds from exponential decay and logarithmic coefficient growth -/

open Filter Asymptotics

public section

namespace GoldbachBoundaries.ResidueClass

private theorem eventually_log_add_four_pow_lt_mul (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, Real.log (u + 4) ^ n < c * u := by
  have hshift : Tendsto (fun u : ℝ ↦ u + 4) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have h := ((Real.isLittleO_pow_log_id_atTop (n := n)).comp_tendsto hshift).def
    (show 0 < c / 4 by positivity)
  filter_upwards [h, eventually_ge_atTop (4 : ℝ)] with u hu hpos
  have hlog : 0 ≤ Real.log (u + 4) := Real.log_nonneg (by linarith)
  have hu' : Real.log (u + 4) ^ n ≤ (c / 4) * (u + 4) := by
    simpa only [Function.comp_apply, id_eq, Real.norm_of_nonneg (pow_nonneg hlog _),
      Real.norm_of_nonneg (show 0 ≤ u + 4 by linarith)] using hu
  have hu₂ : c * u / 2 < c * u := by nlinarith
  exact (hu'.trans (by nlinarith)).trans_lt hu₂

/-- Equal weighted magnitudes can force an exponentially small term to match a
larger one only at comparable heights. Their relative gap then beats every
fixed negative power of the logarithmic height. -/
theorem eventually_gap_mul_log_pow_lt (n m : ℕ) {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ U : ℝ, 4 ≤ U ∧ ∀ u v : ℝ, U ≤ u → u ≤ v →
      Real.exp (Real.pi * (v - u)) ≤ K * Real.log (v + 4) ^ n →
      v ≤ 2 * u ∧ (v - u) / u * Real.log (v + 4) ^ m < c := by
  have h₁ := eventually_log_add_four_pow_lt_mul n
    (show 0 < Real.pi / (2 * K) by positivity)
  have h₂ := eventually_log_add_four_pow_lt_mul (n + m)
    (show 0 < c * Real.pi / (2 * K) by positivity)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp (h₁.and h₂)
  refine ⟨max 4 U, le_max_left _ _, ?_⟩
  intro u v hUu huv hexp
  have h₄ : 4 ≤ u := (le_max_left 4 U).trans hUu
  have hu : 0 < u := by linarith
  have hvU : U ≤ v := (le_max_right 4 U).trans (hUu.trans huv)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hlog : 0 ≤ Real.log (v + 4) := Real.log_nonneg (by linarith)
  have hΔ : Real.pi * (v - u) ≤ K * Real.log (v + 4) ^ n :=
    (by linarith [Real.add_one_le_exp (Real.pi * (v - u))] : Real.pi * (v - u) ≤ _).trans hexp
  have hdist : v ≤ 2 * u := by
    have hh := mul_lt_mul_of_pos_left (hU v hvU).1 hK
    have he : K * (Real.pi / (2 * K) * v) = Real.pi * v / 2 := by field_simp
    rw [he] at hh
    nlinarith [hΔ.trans_lt hh]
  refine ⟨hdist, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ hu]
  have hbound := mul_le_mul_of_nonneg_right hΔ (pow_nonneg hlog m)
  have hlim := mul_lt_mul_of_pos_left (hU v hvU).2 hK
  have he : K * (c * Real.pi / (2 * K) * v) = c * Real.pi * (v / 2) := by field_simp
  rw [he] at hlim
  have hlim' : K * Real.log (v + 4) ^ (n + m) < c * Real.pi * u :=
    hlim.trans_le (by gcongr; linarith)
  rw [pow_add] at hlim'
  have hπbound : Real.pi * ((v - u) * Real.log (v + 4) ^ m) <
      Real.pi * (c * u) := by
    nlinarith
  exact lt_of_mul_lt_mul_left hπbound hπ.le

end GoldbachBoundaries.ResidueClass
