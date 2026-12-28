module

public import GoldbachBoundaries.ResidueClass.MixedSymmetry

/-! # A twisted Landau moment detects real character weights on the high tail -/

@[expose] public noncomputable section

open Complex ComplexConjugate Filter Set Topology

namespace GoldbachBoundaries.ResidueClass

variable {q : ℕ} [NeZero q]

/-- Two-sided real character weight with the fixed-prime exponential twist. -/
def classPrimeMoment (a : ZMod q) (p T : ℝ) : ℂ :=
  ∑ᶠ t ∈ Ordinates q ∩ Icc (-T) T,
    ((classOrdinateWeight a t).re : ℂ) * Complex.exp ((t * Real.log p : ℝ) * I)

/-- A normalized moment premise. Fixed-prime Landau for the inducing primitive
functions gives this limit under GRH when p is a prime in class a. -/
def ClassPrimeLandau (a : ZMod q) (p : ℝ) : Prop :=
  Tendsto (fun T : ℝ ↦ classPrimeMoment a p T / (T : ℂ)) atTop
    (𝓝 ((-(Real.log p) / (Real.pi * Real.sqrt p) *
      ((q.totient : ℝ) / 2) * (1 + if a = a⁻¹ then 1 else 0) : ℝ) : ℂ))

theorem exists_high_real_classOrdinateWeight {a : ZMod q} {p : ℝ} (hp : 1 < p)
    (hLandau : ClassPrimeLandau a p) (U : ℝ) :
    ∃ t ∈ Ordinates q, U ≤ t ∧ (classOrdinateWeight a t).re ≠ 0 := by
  classical
  by_contra h
  push Not at h
  let M := max 1 U
  let f : ℝ → ℂ := fun t ↦ ((classOrdinateWeight a t).re : ℂ) *
    Complex.exp ((t * Real.log p : ℝ) * I)
  have hf (t : ℝ) (ht : t ∈ Ordinates q) (hout : t ∉ Icc (-M) M) : f t = 0 := by
    have hRe : (classOrdinateWeight a t).re = 0 := by
      by_cases hpos : M < t
      · exact h t ht ((le_max_right 1 U).trans hpos.le)
      · have hneg : t < -M := by
          by_contra hn
          exact hout ⟨le_of_not_gt hn, le_of_not_gt hpos⟩
        have hn := h (-t) (neg_mem_Ordinates ht) (by dsimp [M] at hneg; linarith [le_max_right 1 U])
        simpa only [classOrdinateWeight_neg, conj_re] using hn
    simp [f, hRe]
  have hConstant : ∀ᶠ T : ℝ in atTop, classPrimeMoment a p T = classPrimeMoment a p M := by
    filter_upwards [eventually_ge_atTop M] with T hT
    unfold classPrimeMoment
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_Ordinates_inter (-T) T),
      finsum_mem_eq_finite_toFinset_sum _ (finite_Ordinates_inter (-M) M)]
    symm
    apply Finset.sum_subset
    · intro t ht
      have ht' := (finite_Ordinates_inter (q := q) (-M) M).mem_toFinset.mp ht
      exact (finite_Ordinates_inter (-T) T).mem_toFinset.mpr
        ⟨ht'.1, ⟨by linarith [ht'.2.1], ht'.2.2.trans hT⟩⟩
    · intro t ht hnot
      have ht' := (finite_Ordinates_inter (q := q) (-T) T).mem_toFinset.mp ht
      apply hf t ht'.1
      intro hsmall
      exact hnot ((finite_Ordinates_inter (-M) M).mem_toFinset.mpr ⟨ht'.1, hsmall⟩)
  have hInv : Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹) atTop (𝓝 0) := by
    have hReal : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hReal
  have hZero : Tendsto (fun T : ℝ ↦ classPrimeMoment a p T / (T : ℂ)) atTop (𝓝 0) := by
    have hn := (tendsto_const_nhds (x := classPrimeMoment a p M)).mul hInv
    have he : (fun T : ℝ ↦ classPrimeMoment a p M * (T : ℂ)⁻¹) =ᶠ[atTop]
        fun T : ℝ ↦ classPrimeMoment a p T / (T : ℂ) := by
      filter_upwards [hConstant] with T hT
      rw [hT, div_eq_mul_inv]
    simpa only [mul_zero] using hn.congr' he
  have hlim := tendsto_nhds_unique hZero hLandau
  have hne : (-(Real.log p) / (Real.pi * Real.sqrt p) *
      ((q.totient : ℝ) / 2) * (1 + if a = a⁻¹ then 1 else 0) : ℝ) ≠ 0 := by
    have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have hlog : 0 < Real.log p := Real.log_pos hp
    have hdenom : 0 < Real.pi * Real.sqrt p := by positivity
    have he : 0 < (1 + if a = a⁻¹ then 1 else 0 : ℝ) := by split <;> norm_num
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hlog.ne') hdenom.ne')
      (by positivity)) he.ne'
  exact hne (Complex.ofReal_eq_zero.mp hlim.symm)

end GoldbachBoundaries.ResidueClass
