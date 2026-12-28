module

public import GoldbachBoundaries.ResidueClass.MixedHeatInputs
public import GoldbachBoundaries.ResidueClass.RealPoint
public import Batteries.Tactic.OpenPrivate
import all GoldbachBoundaries.ResidueClass.RealPoint

/-! # Reflection of the aggregated mixed character coefficients -/

@[expose] public noncomputable section

open Complex ComplexConjugate Filter Set Topology

namespace GoldbachBoundaries.ResidueClass

open private logDeriv_lFunction_inv_eq_conj from GoldbachBoundaries.ResidueClass.RealPoint

variable {q : ℕ} [NeZero q]

theorem DAt_conj (a : ZMod q) {s : ℂ} (hs : s ≠ 1) :
    DAt a (conj s) = conj (DAt a s) := by
  have hsc : conj s ≠ 1 := by
    intro h
    exact hs (by simpa using congrArg conj h)
  unfold DAt
  rw [map_mul, map_inv₀, conj_natCast, map_sum]
  congr 1
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, χ⁻¹ a⁻¹ * -logDeriv (χ⁻¹).LFunction (conj s) :=
      (Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q)) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [logDeriv_lFunction_inv_eq_conj χ hsc, conj_conj, map_mul, map_neg]
      simp [← MulChar.star_apply']

theorem classOrdinateWeight_neg (a : ZMod q) (t : ℝ) :
    classOrdinateWeight a (-t) = conj (classOrdinateWeight a t) := by
  let z := criticalPoint t
  have hz : z ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num [z, criticalPoint_re] at this
  have hzneg : criticalPoint (-t) = conj z := by
    apply Complex.ext <;> simp [z, criticalPoint_re, criticalPoint_im]
  have hzc : conj z ≠ 1 := by
    intro h
    exact hz (by simpa using congrArg conj h)
  have hr := hasResidue_DAt_critical a t
  have hrc := hzneg ▸ hasResidue_DAt_critical a (-t)
  have hc : Tendsto (fun w : ℂ ↦ conj w) (𝓝[≠] (conj z)) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (continuous_conj.tendsto (conj z)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro h
      exact hw (by simpa using congrArg conj h)
  have htransport : HasResidue (DAt a) (conj z)
      (conj (-principalWeight q * classOrdinateWeight a t)) := by
    refine ((continuous_conj.tendsto _).comp (hr.comp hc)).congr' ?_
    filter_upwards [(isOpen_compl_singleton.mem_nhds (show conj z ∈ ({1}ᶜ : Set ℂ) from hzc))
      |> eventually_nhdsWithin_of_eventually_nhds] with w hw
    simp only [Function.comp_apply, map_mul, map_sub, conj_conj, DAt_conj a hw, z]
  have he := hrc.unique htransport
  simp only [principalWeight, map_mul, map_neg, map_inv₀, conj_natCast] at he
  exact mul_left_cancel₀
    (neg_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'))) he

theorem ordinateWeight_neg_eq (t : ℝ) : ordinateWeight q (-t) = ordinateWeight q t := by
  have h := classOrdinateWeight_neg (1 : ZMod q) t
  simp only [classOrdinateWeight_one, conj_natCast] at h
  exact_mod_cast h

theorem neg_mem_Ordinates {t : ℝ} (ht : t ∈ Ordinates q) : -t ∈ Ordinates q := by
  simpa [Ordinates, ordinateWeight_neg_eq] using ht

end GoldbachBoundaries.ResidueClass
