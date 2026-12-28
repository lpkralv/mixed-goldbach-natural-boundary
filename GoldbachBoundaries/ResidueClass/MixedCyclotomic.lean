module

public import GoldbachBoundaries.ResidueClass.MixedWeights
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.Norm

/-! # Cyclotomic norm bounds for mixed character coefficients -/

@[expose] public noncomputable section

open Complex ComplexConjugate

namespace GoldbachBoundaries.ResidueClass

section FieldNorm

variable {K : Type*} [Field K] [NumberField K]

/-- The field norm controls one specified complex embedding when all the other embedding
norms have a common bound. The exponent includes every embedding other than the specified one. -/
theorem one_le_norm_embedding_mul_pow_of_isIntegral
    (ι : K →ₐ[ℚ] ℂ) {x : K} (hx : IsIntegral ℤ x) (hne : x ≠ 0)
    {H : ℝ} (hH : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ H) :
    1 ≤ ‖ι x‖ * H ^ (Fintype.card (K →ₐ[ℚ] ℂ) - 1) := by
  classical
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  have hmne : m ≠ 0 := by
    intro h
    apply (Algebra.norm_ne_zero_iff.mpr hne : Algebra.norm ℚ x ≠ 0)
    simpa [h] using hm.symm
  have hmabs : (1 : ℤ) ≤ |m| := Int.one_le_abs hmne
  have hnint : 1 ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ := by
    rw [← hm, ← IsScalarTower.algebraMap_apply ℤ ℚ ℂ]
    change 1 ≤ ‖(m : ℂ)‖
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast hmabs
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ ι)] at hnint
  refine hnint.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc
    (∏ σ ∈ Finset.univ.erase ι, ‖σ x‖) ≤ ∏ _σ ∈ Finset.univ.erase ι, H :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => hH σ
    _ = H ^ (Fintype.card (K →ₐ[ℚ] ℂ) - 1) := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ι), Finset.card_univ]

end FieldNorm

variable (q : ℕ) [NeZero q]

/-- A cyclotomic field containing the values of the characters modulo q. -/
abbrev MixedCyclotomicField := CyclotomicField (Fintype.card (ZMod q)ˣ) ℚ

/-- The fixed embedding used to recover the complex coefficients of the mixed series. -/
def mixedCyclotomicEmbedding : MixedCyclotomicField q →ₐ[ℚ] ℂ :=
  IsAlgClosed.lift

variable {q}

private theorem character_inv_pow_card (χ : DirichletCharacter ℂ q) {a : ZMod q}
    (ha : IsUnit a) : χ a⁻¹ ^ Fintype.card (ZMod q)ˣ = 1 := by
  let u := ha.unit⁻¹
  have hu : u ^ Fintype.card (ZMod q)ˣ = 1 := pow_card_eq_one
  have hval : (u : ZMod q) = a⁻¹ := by
    change (↑(ha.unit⁻¹) : ZMod q) = a⁻¹
    rw [← ZMod.inv_coe_unit, ha.unit_spec]
  rw [← hval, ← map_pow, ← Units.val_pow_eq_pow_val, hu]
  simp

private theorem exists_cyclotomic_character_inv (f : ℂ →+* ℂ) (χ : DirichletCharacter ℂ q) {a : ZMod q}
    (ha : IsUnit a) : ∃ x : MixedCyclotomicField q,
      mixedCyclotomicEmbedding q x = f (χ a⁻¹) ∧ x ^ Fintype.card (ZMod q)ˣ = 1 := by
  let n := Fintype.card (ZMod q)ˣ
  let : NeZero n := ⟨Fintype.card_ne_zero⟩
  let : NeZero (n : ℚ) := ⟨by exact_mod_cast NeZero.ne n⟩
  let : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension (n := n) (K := ℚ)
  let ζ := IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  have hf : f (χ a⁻¹) ^ n = 1 := by rw [← map_pow, character_inv_pow_card χ ha, map_one]
  obtain ⟨j, _, hj⟩ := (hζ.map_of_injective (mixedCyclotomicEmbedding q).injective)
    |>.eq_pow_of_pow_eq_one hf
  refine ⟨ζ ^ j, ?_, ?_⟩
  · rw [map_pow]
    exact hj
  · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- Lift a character-weighted multiplicity to an algebraic integer, with the ordinate's
total multiplicity bounding its norm in every embedding. -/
private theorem exists_cyclotomic_classOrdinateWeight_map (f : ℂ →+* ℂ) {a : ZMod q} (ha : IsUnit a) (t : ℝ) :
    ∃ x : MixedCyclotomicField q, IsIntegral ℤ x ∧
      mixedCyclotomicEmbedding q x = f (classOrdinateWeight a t) ∧
      ∀ σ : MixedCyclotomicField q →ₐ[ℚ] ℂ, ‖σ x‖ ≤ (ordinateWeight q t : ℝ) := by
  classical
  choose g hg hpow using fun χ : DirichletCharacter ℂ q ↦ exists_cyclotomic_character_inv f χ ha
  let m (χ : DirichletCharacter ℂ q) := primitiveMult χ (criticalPoint t)
  refine ⟨∑ χ, g χ * (m χ : MixedCyclotomicField q), ?_, ?_, ?_⟩
  · refine IsIntegral.sum _ fun χ _ ↦ IsIntegral.mul ?_ (isIntegral_natCast _)
    exact IsIntegral.of_pow Fintype.card_pos (by rw [hpow]; exact isIntegral_one)
  · simp only [map_sum, map_mul, map_natCast, hg, m, classOrdinateWeight]
  · intro σ
    unfold ordinateWeight totalMult
    push_cast
    simp only [map_sum, map_mul, map_natCast]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
    have hσ : (σ (g χ)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, hpow, map_one]
    simp [Complex.norm_eq_one_of_pow_eq_one hσ Fintype.card_ne_zero, m]

/-- The symmetrized coefficient lifts integrally, with one bound holding in every embedding. -/
private theorem exists_cyclotomic_symmetrizedClassOrdinateWeight_map (f : ℂ →+* ℂ) {a b : ZMod q}
    (ha : IsUnit a) (hb : IsUnit b) (t t' : ℝ) :
    ∃ x : MixedCyclotomicField q, IsIntegral ℤ x ∧
      mixedCyclotomicEmbedding q x = f
        (classOrdinateWeight a t * classOrdinateWeight b t' +
        classOrdinateWeight a t' * classOrdinateWeight b t) ∧
      ∀ σ : MixedCyclotomicField q →ₐ[ℚ] ℂ,
        ‖σ x‖ ≤ 2 * (ordinateWeight q t : ℝ) * (ordinateWeight q t' : ℝ) := by
  obtain ⟨x₁, hi₁, hx₁, hb₁⟩ := exists_cyclotomic_classOrdinateWeight_map f ha t
  obtain ⟨x₂, hi₂, hx₂, hb₂⟩ := exists_cyclotomic_classOrdinateWeight_map f hb t'
  obtain ⟨x₃, hi₃, hx₃, hb₃⟩ := exists_cyclotomic_classOrdinateWeight_map f ha t'
  obtain ⟨x₄, hi₄, hx₄, hb₄⟩ := exists_cyclotomic_classOrdinateWeight_map f hb t
  refine ⟨x₁ * x₂ + x₃ * x₄, (hi₁.mul hi₂).add (hi₃.mul hi₄), ?_, ?_⟩
  · simp only [map_add, map_mul, hx₁, hx₂, hx₃, hx₄]
  · intro σ
    rw [map_add, map_mul, map_mul]
    calc
      ‖σ x₁ * σ x₂ + σ x₃ * σ x₄‖ ≤ ‖σ x₁‖ * ‖σ x₂‖ + ‖σ x₃‖ * ‖σ x₄‖ := by
        simpa only [norm_mul] using norm_add_le (σ x₁ * σ x₂) (σ x₃ * σ x₄)
      _ ≤ (ordinateWeight q t : ℝ) * (ordinateWeight q t' : ℝ) +
          (ordinateWeight q t' : ℝ) * (ordinateWeight q t : ℝ) := by
        gcongr
        exacts [hb₁ σ, hb₂ σ, hb₃ σ, hb₄ σ]
      _ = _ := by ring

/-- The degree factor used in the norm estimates, counted by complex embeddings. -/
abbrev mixedCyclotomicEmbeddingCount (q : ℕ) [NeZero q] :=
  Fintype.card (MixedCyclotomicField q →ₐ[ℚ] ℂ)

/-- The symmetrized character coefficient of the two orderings of an ordinate pair. -/
def symmetrizedClassOrdinateWeight (a b : ZMod q) (t t' : ℝ) : ℂ :=
  classOrdinateWeight a t * classOrdinateWeight b t' +
  classOrdinateWeight a t' * classOrdinateWeight b t

/-- The symmetrized coefficient is an algebraic integer of the cyclotomic field, with
a uniform upper bound on the norm of every conjugate. -/
theorem exists_cyclotomic_symmetrizedClassOrdinateWeight {a b : ZMod q}
    (ha : IsUnit a) (hb : IsUnit b) (t t' : ℝ) :
    ∃ x : MixedCyclotomicField q, IsIntegral ℤ x ∧
      mixedCyclotomicEmbedding q x = symmetrizedClassOrdinateWeight a b t t' ∧
      ∀ σ : MixedCyclotomicField q →ₐ[ℚ] ℂ,
        ‖σ x‖ ≤ 2 * (ordinateWeight q t : ℝ) * (ordinateWeight q t' : ℝ) := by
  simpa [symmetrizedClassOrdinateWeight] using
    exists_cyclotomic_symmetrizedClassOrdinateWeight_map (RingHom.id ℂ) ha hb t t'

/-- A nonzero symmetrized coefficient obeys the field-norm lower bound. -/
theorem one_le_norm_symmetrizedClassOrdinateWeight_mul_pow {a b : ZMod q}
    (ha : IsUnit a) (hb : IsUnit b) (t t' : ℝ)
    (hne : symmetrizedClassOrdinateWeight a b t t' ≠ 0) :
    1 ≤ ‖symmetrizedClassOrdinateWeight a b t t'‖ *
      (2 * (ordinateWeight q t : ℝ) * (ordinateWeight q t' : ℝ)) ^
        (mixedCyclotomicEmbeddingCount q - 1) := by
  obtain ⟨x, hix, hx, hnorm⟩ := exists_cyclotomic_symmetrizedClassOrdinateWeight ha hb t t'
  have hxne : x ≠ 0 := fun h ↦ hne (by simpa [h] using hx.symm)
  simpa only [hx] using one_le_norm_embedding_mul_pow_of_isIntegral
    (mixedCyclotomicEmbedding q) hix hxne hnorm

/-- The inverse-power form of the lower bound for a nonzero coefficient. -/
theorem inv_pow_le_norm_symmetrizedClassOrdinateWeight {a b : ZMod q}
    (ha : IsUnit a) (hb : IsUnit b) (t t' : ℝ)
    (hne : symmetrizedClassOrdinateWeight a b t t' ≠ 0) :
    ((2 * (ordinateWeight q t : ℝ) * (ordinateWeight q t' : ℝ)) ^
      (mixedCyclotomicEmbeddingCount q - 1))⁻¹ ≤ ‖symmetrizedClassOrdinateWeight a b t t'‖ := by
  let H : ℝ := 2 * (ordinateWeight q t : ℝ) * (ordinateWeight q t' : ℝ)
  let D := mixedCyclotomicEmbeddingCount q - 1
  have h : 1 ≤ ‖symmetrizedClassOrdinateWeight a b t t'‖ * H ^ D :=
    one_le_norm_symmetrizedClassOrdinateWeight_mul_pow ha hb t t' hne
  have hpos : 0 < H ^ D :=
    (mul_pos_iff_of_pos_left (norm_pos_iff.mpr hne)).mp (zero_lt_one.trans_le h)
  exact (inv_le_iff_one_le_mul₀ hpos).mpr (by simpa only [mul_comm] using h)

/-- The imaginary determinant of two symmetrized coefficients is either zero or has
the lower bound obtained by taking the norm of its cyclotomic integer multiple. -/
theorem one_le_abs_im_symmetrizedClassOrdinateWeight_mul_pow {a b : ZMod q}
    (ha : IsUnit a) (hb : IsUnit b) (t₁ t₂ s₁ s₂ : ℝ) :
    let d := symmetrizedClassOrdinateWeight a b t₁ t₂
    let e := symmetrizedClassOrdinateWeight a b s₁ s₂
    let H := 2 * (ordinateWeight q t₁ : ℝ) * (ordinateWeight q t₂ : ℝ)
    let J := 2 * (ordinateWeight q s₁ : ℝ) * (ordinateWeight q s₂ : ℝ)
    (d * conj e).im ≠ 0 →
      1 ≤ 2 * |(d * conj e).im| * (2 * H * J) ^ (mixedCyclotomicEmbeddingCount q - 1) := by
  intro d e H J him
  obtain ⟨x, hix, hx, hbx⟩ := exists_cyclotomic_symmetrizedClassOrdinateWeight ha hb t₁ t₂
  obtain ⟨y, hiy, hy, hby⟩ := exists_cyclotomic_symmetrizedClassOrdinateWeight ha hb s₁ s₂
  obtain ⟨xc, hixc, hxc, hbxc⟩ :=
    exists_cyclotomic_symmetrizedClassOrdinateWeight_map (starRingEnd ℂ) ha hb t₁ t₂
  obtain ⟨yc, hiyc, hyc, hbyc⟩ :=
    exists_cyclotomic_symmetrizedClassOrdinateWeight_map (starRingEnd ℂ) ha hb s₁ s₂
  let z := x * yc - xc * y
  have hι : mixedCyclotomicEmbedding q z = (↑(2 * (d * conj e).im) : ℂ) * I := by
    simp only [z, map_sub, map_mul, hx, hy, hxc, hyc, symmetrizedClassOrdinateWeight]
    change d * conj e - conj d * e = _
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  have hnorm : ‖mixedCyclotomicEmbedding q z‖ = 2 * |(d * conj e).im| := by
    rw [hι, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    rw [abs_two]
  have hzne : z ≠ 0 := by
    intro hz
    have := hnorm
    rw [hz, map_zero, norm_zero] at this
    exact (mul_ne_zero (by norm_num) (abs_ne_zero.mpr him)) this.symm
  have hbound (σ : MixedCyclotomicField q →ₐ[ℚ] ℂ) : ‖σ z‖ ≤ 2 * H * J := by
    simp only [z, map_sub, map_mul]
    calc
      ‖σ x * σ yc - σ xc * σ y‖ ≤ ‖σ x‖ * ‖σ yc‖ + ‖σ xc‖ * ‖σ y‖ := by
        simpa only [norm_mul] using norm_sub_le (σ x * σ yc) (σ xc * σ y)
      _ ≤ H * J + H * J := by
        gcongr
        exacts [hbx σ, hbyc σ, hbxc σ, hby σ]
      _ = _ := by ring
  have hi : IsIntegral ℤ z := (hix.mul hiyc).sub (hixc.mul hiy)
  simpa only [hnorm] using one_le_norm_embedding_mul_pow_of_isIntegral
    (mixedCyclotomicEmbedding q) hi hzne hbound

end GoldbachBoundaries.ResidueClass
