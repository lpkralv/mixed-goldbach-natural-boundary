module

public import GoldbachBoundaries.ResidueClass.MixedModFive
public import GoldbachBoundaries.ResidueClass.MixedMoment
public import GoldbachBoundaries.ResidueClass.MixedRemainder
public import GoldbachBoundaries.ResidueClass.BoundaryDensity
public import Batteries.Tactic.OpenPrivate
import all GoldbachBoundaries.ResidueClass.BoundaryDensity

/-! # The modulo-five Goldbach boundary with up to two contributing pairs -/

@[expose] public noncomputable section

open Complex ComplexConjugate Filter Set

namespace GoldbachBoundaries.ResidueClass

open private finite_low_sums from GoldbachBoundaries.ResidueClass.BoundaryDensity

private theorem zeta_ordinate_mem {q : ℕ} [NeZero q] (hGRH : GRH q) {ρ : ℂ} (hρ : ρ ∈ NontrivialZeros) :
    ρ.im ∈ Ordinates q := by
  apply mem_Ordinates_of_zetaZero hρ
  exact hGRH 1 ρ ((primitiveZeros_one (q := q)).symm ▸ hρ)

/-- The pair count is a bound on nonzero unordered contributions, locally in an
arbitrary real interval. Excluding diagonals here is harmless for the proof,
which removes all low-ordinate representations in its chosen window. -/
def LocalTwoPairBound {q : ℕ} [NeZero q] (a b : ZMod q) : Prop :=
  ∀ L R : ℝ, L < R → ∃ L' R' : ℝ, L' < R' ∧ Ioo L' R' ⊆ Ioo L R ∧
    ∀ τ ∈ Ioo L' R', τ ≠ 0 → ∀ i j k : OrientedPair q τ,
      mixedOrientedContribution a b i ≠ 0 → mixedOrientedContribution a b j ≠ 0 →
      mixedOrientedContribution a b k ≠ 0 → j ≠ i → k = i ∨ k = j

private def ratio {q : ℕ} [NeZero q] (b : ZMod q) (t : ℝ) : ℂ :=
  classOrdinateWeight b t / (ordinateWeight q t : ℂ)

private theorem ratio_re_ne_zero {q : ℕ} [NeZero q] (b : ZMod q) {t : ℝ}
    (ht : t ∈ Ordinates q) (hne : (classOrdinateWeight b t).re ≠ 0) :
    (ratio b t).re ≠ 0 := by
  have h : 0 < ordinateWeight q t := ht
  have hR : (0 : ℝ) < (ordinateWeight q t : ℝ) := by exact_mod_cast h
  unfold ratio
  have heq : (ordinateWeight q t : ℂ) = ((ordinateWeight q t : ℝ) : ℂ) := by simp
  rw [heq, div_eq_mul_inv, ← ofReal_inv, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_ne_zero hne (inv_ne_zero hR.ne')

private theorem ratio_eq_neg_conj_of_symmetrized_eq_zero {q : ℕ} [NeZero q]
    (b : ZMod q) {u w : ℝ} (hu : u ∈ Ordinates q) (hw : w ∈ Ordinates q)
    (h : classOrdinateWeight (1 : ZMod q) (-w) * classOrdinateWeight b u +
      classOrdinateWeight (1 : ZMod q) u * classOrdinateWeight b (-w) = 0) :
    ratio b u = -conj (ratio b w) := by
  have hU : (ordinateWeight q u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hu)
  have hW : (ordinateWeight q w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hw)
  simp only [classOrdinateWeight_one, conj_natCast,
    classOrdinateWeight_neg] at h
  unfold ratio
  rw [map_div₀, conj_natCast, ← neg_div, div_eq_div_iff hU hW]
  linear_combination h

private theorem exists_ordinate_close {q : ℕ} [NeZero q] (hGRH : GRH q) (hGap : Paper2.ZLittlewood)
    (ε : ℝ) (hε : 0 < ε) : ∃ T, ∀ x ≥ T, ∃ t ∈ Ordinates q, |t - x| < ε := by
  obtain ⟨T, hT⟩ := Paper2.M5.exists_ordinate_in_interval hGap hε
  refine ⟨T, fun x hx ↦ ?_⟩
  obtain ⟨ρ, hρ, hlo, hhi⟩ := hT x hx
  exact ⟨ρ.im, zeta_ordinate_mem hGRH hρ, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem exists_nearby_nonzero_mixed_atom {q : ℕ} [NeZero q]
    (hGRH : GRH q) (hGap : Paper2.ZLittlewood)
    {b : ZMod q} (hCount : LocalTwoPairBound 1 b)
    (hNoCancel : ∀ Y > 0, ∃ U : ℝ, 2 * Y ≤ U ∧ 4 ≤ U ∧
      ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ Y → ∀ i j : OrientedPair q τ,
      i ≠ j → U ≤ orientedHeight i → U ≤ orientedHeight j →
      mixedOrientedContribution 1 b i ≠ 0 → mixedOrientedContribution 1 b j ≠ 0 →
      mixedOrientedContribution 1 b i + mixedOrientedContribution 1 b j ≠ 0)
    {p : ℝ} (hp : 1 < p) (hLandau : ClassPrimeLandau b p) (x ε : ℝ) (hε : 0 < ε) :
    ∃ τ, τ ≠ x ∧ |τ - x| < ε ∧ weightedAtom (mixedPairWeight 1 b) τ ≠ 0 := by
  apply exists_nearby_nonzero_atom_of_ratio_rigidity (I := Ordinates q) (r := ratio b)
    (exists_ordinate_close hGRH hGap) _ _ x hε
  · intro T
    obtain ⟨t, ht, hT, hr⟩ := exists_high_real_classOrdinateWeight hp hLandau T
    exact ⟨t, ht, hT, ratio_re_ne_zero b ht hr⟩
  · intro L R hLR hZero
    let L₀ := (2 * L + R) / 3
    let R₀ := (L + 2 * R) / 3
    have hL₀ : L < L₀ := by dsimp [L₀]; linarith
    have hR₀ : R₀ < R := by dsimp [R₀]; linarith
    have hLR₀ : L₀ < R₀ := by dsimp [L₀, R₀]; linarith
    obtain ⟨Lc, Rc, hLcRc, hSub, hTwo⟩ := hCount L₀ R₀ hLR₀
    let Y := |L| + |R| + 1
    have hY : 0 < Y := by positivity
    have hWin (τ : ℝ) (ht : τ ∈ Ioo L R) : |τ| ≤ Y := by
      rw [abs_le]
      dsimp [Y]
      exact ⟨by linarith [ht.1, neg_abs_le L, abs_nonneg R],
        by linarith [ht.2, le_abs_self R, abs_nonneg L]⟩
    obtain ⟨U, hUY, hU4, hHigh⟩ := hNoCancel Y hY
    let bad := {τ : ℝ | |τ| ≤ Y ∧ ∃ r : pairFibre q τ,
      |(r.val.1 : ℝ)| ≤ U ∨ |(r.val.2 : ℝ)| ≤ U}
    have hBad : (bad ∪ {0}).Finite := (finite_low_sums Y U hY.le).union (finite_singleton 0)
    obtain ⟨Ls, Rs, hLsRs, hsSub⟩ := Phi2Proof.exists_Ioo_subset_diff_finite hLcRc hBad
    have hInner := (Ioo_subset_Ioo_iff hLsRs).mp (fun t ht ↦ hSub (hsSub ht).1)
    refine ⟨Ls, Rs, U, hL₀.trans_le hInner.1, hLsRs, hInner.2.trans_lt hR₀, ?_⟩
    intro u w hu hw hUu hUw hDiff
    let τ := u - w
    have hτc : τ ∈ Ioo Lc Rc := (hsSub hDiff).1
    have hτ : τ ∈ Ioo L R := ⟨hL₀.trans (hSub hτc).1, (hSub hτc).2.trans hR₀⟩
    have hnBad := (hsSub hDiff).2
    have hτ₀ : τ ≠ 0 := fun h ↦ hnBad (Or.inr h)
    have hτY := hWin τ hτ
    have hLarge (r : pairFibre q τ) : U < |(r.val.1 : ℝ)| ∧ U < |(r.val.2 : ℝ)| := by
      exact ⟨lt_of_not_ge (fun h ↦ hnBad (Or.inl ⟨hτY, r, Or.inl h⟩)),
        lt_of_not_ge (fun h ↦ hnBad (Or.inl ⟨hτY, r, Or.inr h⟩))⟩
    have hNoDiag (r : pairFibre q τ) : (r.val.1 : ℝ) ≠ (r.val.2 : ℝ) := by
      intro he
      have hsum : (r.val.1 : ℝ) + r.val.2 = τ := r.property
      have hB := congrArg abs hsum
      rw [← he, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hB
      linarith [(hLarge r).1]
    have hHeight (r : OrientedPair q τ) : U ≤ orientedHeight r := by
      have hr := hLarge r.val
      have hsum : (r.val.val.1 : ℝ) + r.val.val.2 = τ := r.val.property
      have hord : (r.val.val.1 : ℝ) < (r.val.val.2 : ℝ) := r.property
      have hneg : (r.val.val.1 : ℝ) < 0 := by
        by_contra! hn
        rw [abs_of_nonneg hn] at hr
        linarith [(abs_le.mp hτY).2]
      unfold orientedHeight
      rw [abs_of_neg hneg] at hr
      exact hr.1.le
    let r : OrientedPair q τ :=
      ⟨⟨(⟨-w, neg_mem_Ordinates hw⟩, ⟨u, hu⟩), by
        change -w + u = u - w
        ring⟩, by change -w < u; linarith⟩
    have hC := orientedContribution_eq_zero_of_weightedAtom_eq_zero (mixedPairWeight 1 b)
      (summable_norm_mixedPairWeight hGRH 1 b) hNoDiag (hTwo τ hτc hτ₀)
      (fun i j hji hi hj ↦ hHigh hτ₀ hτY i j hji.symm (hHeight i) (hHeight j) hi hj)
      (hZero τ hτ) r
    change mixedOrientedContribution 1 b r = 0 at hC
    rw [mixedOrientedContribution_eq] at hC
    have hα : principalWeight q ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne')
    have hz := (mul_eq_zero.mp hC).resolve_left (pow_ne_zero _ hα)
    exact ratio_eq_neg_conj_of_symmetrized_eq_zero b hu hw
      ((mul_eq_zero.mp hz).resolve_right (bKer_ne_zero _ _))

/-- Actual mixed Goldbach series modulo five under the named classical
analytic inputs and the local two-pair hypothesis. -/
theorem modFive_mixedGoldbach_natural_boundary (hGRH : GRH 5) (hZ3 : Paper2.Z3)
    (hLocal : LogDerivPrimitiveLocal 5) (hGap : Paper2.ZLittlewood)
    {b : ZMod 5} (hb : IsUnit b) (hCount : LocalTwoPairBound 1 b)
    {p : ℝ} (hp : 1 < p) (hLandau : ClassPrimeLandau b p) :
    EqOn (mixedPhi2Continuation 1 b) (mixedPhi2 1 b) (halfPlane 2) ∧
      MeromorphicOn (mixedPhi2Continuation 1 b) HH ∧
      IsNaturalBoundary (mixedPhi2Continuation 1 b) HH lineOne := by
  obtain ⟨hEq, hMer⟩ := mixedPhi2_continues hGRH hZ3 hLocal isUnit_one hb
  obtain ⟨C, hC⟩ := exists_norm_mixedSmallRemainder_bound hGRH hZ3 hLocal isUnit_one hb
  refine ⟨hEq, hMer, isNaturalBoundary_mixedPhi2Continuation hGRH
    (meromorphic_DAt 1) (meromorphic_DAt b) (by norm_num) hC ?_⟩
  exact exists_nearby_nonzero_mixed_atom hGRH hGap hCount
    (fun _ hY ↦ exists_mixedOrientedContribution_add_ne_zero_mod_five hGRH isUnit_one hb hY)
    hp hLandau

end GoldbachBoundaries.ResidueClass
