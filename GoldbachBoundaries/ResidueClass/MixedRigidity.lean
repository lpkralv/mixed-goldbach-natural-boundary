module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Rigidity from vanishing mixed coefficients in an interval -/

open Complex ComplexConjugate Set

public section

namespace GoldbachBoundaries.ResidueClass

/-- Eventual proximity to a set transports any local equality to the whole tail. -/
private theorem eq_on_tail_of_local {I : Set ℝ} {r : ℝ → ℂ} {e T : ℝ}
    (he : 0 < e)
    (hGap : ∀ x ≥ T, ∃ t ∈ I, |t - x| < e)
    (hLocal : ∀ u v, u ∈ I → v ∈ I → T - e ≤ u → T - e ≤ v →
      |u - v| < 4 * e → r u = r v) :
    ∃ c : ℂ, ∀ t ∈ I, T ≤ t → r t = c := by
  obtain ⟨t₀, ht₀, hclose₀⟩ := hGap T le_rfl
  refine ⟨r t₀, ?_⟩
  have hchain : ∀ n : ℕ, ∀ t ∈ I, T - e ≤ t →
      |t - (T + (n : ℝ) * e)| < e → r t = r t₀ := by
    intro n
    induction n with
    | zero =>
      intro t ht hT hclose
      simp only [Nat.cast_zero, zero_mul, add_zero] at hclose
      apply hLocal t t₀ ht ht₀ hT (by have := (abs_lt.mp hclose₀).1; linarith)
      rw [abs_lt] at hclose hclose₀ ⊢
      constructor <;> linarith
    | succ n ih =>
      intro t ht hT hclose
      have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hc : T ≤ T + (n : ℝ) * e := by nlinarith
      obtain ⟨v, hv, hclosev⟩ := hGap _ hc
      have hTv : T - e ≤ v := by have := (abs_lt.mp hclosev).1; linarith
      refine (hLocal t v ht hv hT hTv ?_).trans (ih v hv hTv hclosev)
      rw [Nat.cast_succ, add_mul, one_mul, abs_lt] at hclose
      rw [abs_lt] at hclosev ⊢
      constructor <;> linarith
  intro t ht hT
  let x := (t - T) / e
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hT) he.le
  have hlo : (↑(⌊x⌋₊) : ℝ) ≤ x := Nat.floor_le hx
  have hhi : x < (↑(⌊x⌋₊) : ℝ) + 1 := Nat.lt_floor_add_one x
  apply hchain ⌊x⌋₊ t ht (by linarith)
  have h₁ := (le_div_iff₀ he).mp hlo
  have h₂ := (div_lt_iff₀ he).mp hhi
  rw [abs_lt]
  constructor <;> linarith

/-- If every high pair whose difference lies in an open interval has vanishing
symmetrized ratio, then the real part of the ratio vanishes throughout the tail. -/
theorem eventually_re_eq_zero_of_pair_ratio {I : Set ℝ} {r : ℝ → ℂ} {L R U : ℝ}
    (hLR : L < R)
    (hGap : ∀ ε > 0, ∃ T, ∀ x ≥ T, ∃ t ∈ I, |t - x| < ε)
    (hPair : ∀ u w, u ∈ I → w ∈ I → U ≤ u → U ≤ w →
      u - w ∈ Ioo L R → r u = -conj (r w)) :
    ∃ T, ∀ t ∈ I, T ≤ t → (r t).re = 0 := by
  let e := (R - L) / 16
  let m := (R + L) / 2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨G, hG⟩ := hGap e he
  let T := max G U + |m| + 4 * e
  have hTG : G ≤ T := by dsimp [T]; linarith [le_max_left G U, abs_nonneg m]
  have hwitness : ∀ u, T - e ≤ u →
      ∃ w ∈ I, U ≤ w ∧ |w - (u - m)| < e := by
    intro u hu
    have hGu : G ≤ u - m := by
      dsimp [T] at hu
      linarith [le_max_left G U, le_abs_self m]
    obtain ⟨w, hw, hc⟩ := hG _ hGu
    refine ⟨w, hw, ?_, hc⟩
    dsimp [T] at hu
    linarith [le_max_right G U, le_abs_self m, (abs_lt.mp hc).1]
  have hwell : ∀ u v w : ℝ, |v - u| < 4 * e →
      |w - (u - m)| < e → v - w ∈ Ioo L R := by
    intro u v w hv hw
    rw [abs_lt] at hv hw
    dsimp [e, m] at hv hw
    exact ⟨by linarith, by linarith⟩
  obtain ⟨c, hc⟩ := eq_on_tail_of_local he (fun x hx => hG x (hTG.trans hx)) (r := r)
    (T := T) (by
      intro u v hu hv hTu hTv huv
      obtain ⟨w, hw, hUw, hclose⟩ := hwitness u hTu
      have hUu : U ≤ u := by
        dsimp [T] at hTu
        linarith [le_max_right G U, abs_nonneg m]
      have hUv : U ≤ v := by
        dsimp [T] at hTv
        linarith [le_max_right G U, abs_nonneg m]
      have hself : |u - u| < 4 * e := by rw [sub_self, abs_zero]; positivity
      have hvu : |v - u| < 4 * e := by rwa [abs_sub_comm]
      exact (hPair u w hu hw hUu hUw (hwell u u w hself hclose)).trans
        (hPair v w hv hw hUv hUw (hwell u v w hvu hclose)).symm)
  have hc' : c = -conj c := by
    obtain ⟨u, hu, huclose⟩ :=
      hG (T + |m| + 3 * e) (by linarith [abs_nonneg m])
    have hTu : T ≤ u := by linarith [abs_nonneg m, (abs_lt.mp huclose).1]
    obtain ⟨w, hw, hUw, hwclose⟩ := hwitness u (by linarith)
    have hTw : T ≤ w := by
      linarith [le_abs_self m, (abs_lt.mp huclose).1, (abs_lt.mp hwclose).1]
    have hUu : U ≤ u := by
      dsimp [T] at hTu
      linarith [le_max_right G U, abs_nonneg m]
    have hself : |u - u| < 4 * e := by rw [sub_self, abs_zero]; positivity
    simpa only [hc u hu hTu, hc w hw hTw] using
      hPair u w hu hw hUu hUw (hwell u u w hself hwclose)
  refine ⟨T, fun t ht hT => ?_⟩
  rw [hc t ht hT]
  have hre := congrArg Complex.re hc'
  simp only [neg_re, conj_re] at hre
  linarith

end GoldbachBoundaries.ResidueClass
