module

public import GoldbachBoundaries.ResidueClass.Smoothed

/-! # Mixed residue-class Goldbach series and Mellin transforms -/

@[expose] public noncomputable section

open Complex Set MeasureTheory

namespace GoldbachBoundaries.ResidueClass

open Phi2Proof.FillA (posNat summable_vonMangoldt_mul_exp_neg)

variable {q : ℕ} (a b : ZMod q)

/-- The von Mangoldt weight restricted to a single residue class. -/
def mangoldtAt (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt.residueClass a n

@[simp] theorem mangoldtAt_zero : mangoldtAt a 0 = 0 :=
  ArithmeticFunction.vonMangoldt.residueClass_apply_zero _

theorem mangoldtAt_nonneg (n : ℕ) : 0 ≤ mangoldtAt a n :=
  ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _

theorem mangoldtAt_le (n : ℕ) : mangoldtAt a n ≤ ArithmeticFunction.vonMangoldt n :=
  ArithmeticFunction.vonMangoldt.residueClass_le _ _

theorem lSeriesSummable_mangoldtAt {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (mangoldtAt a n : ℂ)) s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re <|
    (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt
      (by exact_mod_cast hs)

/-- The character-weighted continuation of the restricted Mangoldt Dirichlet series. -/
def DAt [NeZero q] (s : ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (-logDeriv χ.LFunction s)

theorem DAt_eq_lSeries [NeZero q] (ha : IsUnit a) {s : ℂ} (hs : 1 < s.re) :
    DAt a s = LSeries (fun n ↦ (mangoldtAt a n : ℂ)) s := by
  unfold mangoldtAt
  rw [ArithmeticFunction.vonMangoldt.LSeries_residueClass_eq ha hs]
  simp [DAt, logDeriv_apply, Finset.sum_neg_distrib, mul_neg, neg_mul]

/-- The mixed binary Goldbach series, with the first slot in class `a` and the second in `b`. -/
def mixedPhi2 (s : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, (mangoldtAt a mn.1 : ℂ) * (mangoldtAt b mn.2 : ℂ) *
    ((mn.1 + mn.2 : ℕ) : ℂ) ^ (-s)

@[simp] theorem mixedPhi2_one_one : mixedPhi2 (1 : ZMod q) 1 = Phi2 q := rfl

theorem summable_norm_mixedPhi2 {s : ℂ} (hs : 2 < s.re) :
    Summable (fun mn : ℕ × ℕ =>
      ‖(mangoldtAt a mn.1 : ℂ) * (mangoldtAt b mn.2 : ℂ) *
        ((mn.1 + mn.2 : ℕ) : ℂ) ^ (-s)‖) := by
  have hu := ((finTwoArrowEquiv ℕ).symm.summable_iff.mpr
    (PhiRProof.FillA.mellin_FL_pow' (r := 2) (by omega) (by simpa using hs)).1)
  have hs' : Summable (fun mn : ℕ × ℕ =>
      ‖(ArithmeticFunction.vonMangoldt mn.1 : ℂ) * (ArithmeticFunction.vonMangoldt mn.2 : ℂ) *
        ((mn.1 + mn.2 : ℕ) : ℂ) ^ (-s)‖) := by
    simpa [Function.comp_def, Fin.prod_univ_two, Fin.sum_univ_two] using hu
  refine hs'.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun mn ↦ ?_
  simp only [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mangoldtAt_nonneg _ _),
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mangoldtAt_le a _) (mangoldtAt_le b _) (mangoldtAt_nonneg b _)
      ArithmeticFunction.vonMangoldt_nonneg) (norm_nonneg _)

/-- The exponential generating sum used in the inverse Mellin formula. -/
def smoothedAt (x : ℝ) : ℝ :=
  ∑' n : ℕ, mangoldtAt a n * Real.exp (-((n : ℝ) * x))

theorem summable_smoothedAt_terms {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ ↦ mangoldtAt a n * Real.exp (-((n : ℝ) * x)) :=
  (summable_vonMangoldt_mul_exp_neg hx).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (mangoldtAt_nonneg _ _) (Real.exp_pos _).le)
    (fun _ ↦ mul_le_mul_of_nonneg_right (mangoldtAt_le _ _) (Real.exp_pos _).le)

theorem smoothedAt_nonneg (x : ℝ) : 0 ≤ smoothedAt a x :=
  tsum_nonneg fun _ ↦ mul_nonneg (mangoldtAt_nonneg _ _) (Real.exp_pos _).le

theorem continuousOn_smoothedAt : ContinuousOn (smoothedAt a) (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  have h : ContinuousOn (smoothedAt a) (Ioi (x / 2)) := by
    refine continuousOn_tsum (fun _ ↦ by fun_prop)
      (summable_smoothedAt_terms a (half_pos hx')) fun n y hy ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (mangoldtAt_nonneg _ _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg n))))
      (mangoldtAt_nonneg _ _)
  exact (h.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

theorem exists_smoothedAt_le_exp : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, 1 ≤ x → smoothedAt a x ≤ C * Real.exp (-x) := by
  obtain ⟨C, hC⟩ := Phi2Proof.FillA.FL_continuousOn_and_le_exp.2
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  calc
    smoothedAt a x ≤ Phi2Proof.FL x :=
      (summable_smoothedAt_terms a (by linarith)).tsum_le_tsum
        (fun _ ↦ mul_le_mul_of_nonneg_right (mangoldtAt_le _ _) (Real.exp_pos _).le)
        (summable_vonMangoldt_mul_exp_neg (by linarith))
    _ ≤ C * Real.exp (-x) := hC x hx
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

variable [NeZero q]

/-- The initial Mellin transform is the character average times Gamma. -/
theorem mellin_smoothedAt {z : ℂ} (ha : IsUnit a) (hz : 1 < z.re) :
    MellinConvergent (fun x ↦ (smoothedAt a x : ℂ)) z ∧
      mellin (fun x ↦ (smoothedAt a x : ℂ)) z = Gamma z * DAt a z := by
  let coeff : ℕ → ℂ := fun n ↦ (mangoldtAt a n : ℂ)
  have hw (i : posNat) : 0 < ((i : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero i.prop
  have hF : ∀ x ∈ Ioi (0 : ℝ), HasSum
      (fun i : posNat ↦ coeff i * Real.exp (-((i : ℕ) : ℝ) * x)) (smoothedAt a x : ℂ) := by
    intro x hx
    have h := (summable_smoothedAt_terms a hx).hasSum
    rw [← Complex.hasSum_ofReal] at h
    have h' : HasSum (fun n : ℕ ↦ coeff n * Real.exp (-((n : ℝ) * x))) (smoothedAt a x : ℂ) := by
      simpa only [coeff, ofReal_mul, smoothedAt] using h
    exact (hasSum_subtype_iff_of_support_subset
      (show Function.support (fun n : ℕ ↦ coeff n * Real.exp (-((n : ℝ) * x))) ⊆ posNat from
        fun n hn hzero ↦ hn (by simp [hzero, coeff]))).mpr h' |>.congr_fun
        (fun _ ↦ by simp only [neg_mul, Function.comp_apply])
  have hnorm : Summable (fun i : posNat ↦ ‖coeff i‖ / ((i : ℕ) : ℝ) ^ z.re) := by
    refine ((lSeriesSummable_mangoldtAt a hz).norm.subtype posNat).congr fun i ↦ ?_
    have hn : i.val ≠ 0 := i.prop
    simp only [Function.comp_apply, LSeries.norm_term_eq, ite_eq_right hn, coeff]
  obtain ⟨hconv, hval⟩ := TIdentity.mellin_convergent_and_hasSum_of_exp hw
    (by linarith) hF (continuous_ofReal.comp_continuousOn (continuousOn_smoothedAt a)) hnorm
  refine ⟨hconv, ?_⟩
  have hsupp : Function.support (LSeries.term coeff z) ⊆ posNat :=
    fun n hn hzero ↦ hn (by simp [hzero, LSeries.term_zero])
  rw [← hval.tsum_eq, DAt_eq_lSeries a ha hz, LSeries, ← tsum_subtype_eq_of_support_subset hsupp,
    ← tsum_mul_left]
  exact tsum_congr fun i ↦ by rw [LSeries.term_of_ne_zero i.prop, ofReal_natCast, mul_div_assoc]

omit [NeZero q] in
/-- Termwise Mellin integration for the product of two residue-class heat sums. -/
theorem mellin_smoothedAt_mul {s : ℂ} (hs : 2 < s.re) :
    MellinConvergent (fun x ↦ (smoothedAt a x : ℂ) * (smoothedAt b x : ℂ)) s ∧
      mellin (fun x ↦ (smoothedAt a x : ℂ) * (smoothedAt b x : ℂ)) s =
        Gamma s * mixedPhi2 a b s := by
  let positivePairs : Set (ℕ × ℕ) := {mn | mn.1 ≠ 0 ∧ mn.2 ≠ 0}
  let c : ℕ × ℕ → ℂ := fun mn ↦ (mangoldtAt a mn.1 : ℂ) * (mangoldtAt b mn.2 : ℂ)
  let w : positivePairs → ℝ := fun mn ↦ ((mn.val.1 + mn.val.2 : ℕ) : ℝ)
  have hwNat (mn : positivePairs) : 0 < mn.val.1 + mn.val.2 :=
    Nat.add_pos_left (Nat.pos_of_ne_zero mn.prop.1) _
  have hw (mn : positivePairs) : 0 < w mn := by
    dsimp only [w]
    exact_mod_cast hwNat mn
  have hsupp_c : Function.support c ⊆ positivePairs := by
    intro mn hmn
    exact ⟨fun h ↦ hmn (by simp [c, h]), fun h ↦ hmn (by simp [c, h])⟩
  have hF : ∀ x ∈ Ioi (0 : ℝ), HasSum
      (fun mn : positivePairs ↦ c mn * Real.exp (-w mn * x))
      ((smoothedAt a x : ℂ) * (smoothedAt b x : ℂ)) := by
    intro x hx
    let f := fun n : ℕ ↦ mangoldtAt a n * Real.exp (-(n : ℝ) * x)
    let g := fun n : ℕ ↦ mangoldtAt b n * Real.exp (-(n : ℝ) * x)
    have hf : Summable f := by simpa [f, neg_mul] using summable_smoothedAt_terms a hx
    have hg : Summable g := by simpa [g, neg_mul] using summable_smoothedAt_terms b hx
    have hn : Summable (fun mn : ℕ × ℕ ↦ f mn.1 * g mn.2) :=
      hf.mul_of_nonneg hg
        (fun _ ↦ mul_nonneg (mangoldtAt_nonneg _ _) (Real.exp_pos _).le)
        (fun _ ↦ mul_nonneg (mangoldtAt_nonneg _ _) (Real.exp_pos _).le)
    have hp := hf.hasSum.mul hg.hasSum hn
    rw [← Complex.hasSum_ofReal] at hp
    have hprod : HasSum
        (fun mn : ℕ × ℕ ↦ c mn * Real.exp (-((mn.1 + mn.2 : ℕ) : ℝ) * x))
        ((smoothedAt a x : ℂ) * (smoothedAt b x : ℂ)) := by
      convert hp using 1
      · funext mn
        simp only [c, f, g, Complex.ofReal_mul, Nat.cast_add]
        rw [show -((mn.1 : ℝ) + (mn.2 : ℝ)) * x =
          -(mn.1 : ℝ) * x + -(mn.2 : ℝ) * x by ring, Real.exp_add, Complex.ofReal_mul]
        ring
      · simp [smoothedAt, f, g, neg_mul]
    have hsupp : Function.support
        (fun mn : ℕ × ℕ ↦ c mn * Real.exp (-((mn.1 + mn.2 : ℕ) : ℝ) * x)) ⊆ positivePairs :=
      fun mn hmn ↦ hsupp_c (fun hc ↦ hmn (by simp [hc]))
    exact (hasSum_subtype_iff_of_support_subset hsupp).mpr hprod
  have hcont : ContinuousOn (fun x ↦ (smoothedAt a x : ℂ) * (smoothedAt b x : ℂ)) (Ioi 0) :=
    (continuous_ofReal.comp_continuousOn (continuousOn_smoothedAt a)).mul
      (continuous_ofReal.comp_continuousOn (continuousOn_smoothedAt b))
  have hnorm : Summable (fun mn : positivePairs ↦ ‖c mn‖ / (w mn) ^ s.re) := by
    refine ((summable_norm_mixedPhi2 a b hs).subtype positivePairs).congr fun mn ↦ ?_
    simp only [Function.comp_apply, c, w]
    rw [norm_mul, norm_natCast_cpow_of_pos (hwNat mn), neg_re,
      Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  obtain ⟨hconv, hsum⟩ :=
    TIdentity.mellin_convergent_and_hasSum_of_exp hw (by linarith) hF hcont hnorm
  refine ⟨hconv, ?_⟩
  have hsupp : Function.support
      (fun mn : ℕ × ℕ ↦ c mn * ((mn.1 + mn.2 : ℕ) : ℂ) ^ (-s)) ⊆ positivePairs :=
    fun mn hmn ↦ hsupp_c (fun hc ↦ hmn (by simp [hc]))
  rw [← hsum.tsum_eq, mixedPhi2, ← tsum_subtype_eq_of_support_subset hsupp, ← tsum_mul_left]
  exact tsum_congr fun mn ↦ by
    dsimp only [w]
    rw [ofReal_natCast, cpow_neg, mul_div_assoc, div_eq_mul_inv]

end GoldbachBoundaries.ResidueClass
