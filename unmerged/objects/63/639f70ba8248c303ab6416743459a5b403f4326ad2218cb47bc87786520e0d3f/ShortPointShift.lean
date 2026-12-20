import Q484.HeightFull.ShortInitialShift
import Q484.HeightFull.GridAffineValue
namespace Q484.Height
open Q484.HeightGrid Q484.HeightDisk PowerSeries WeierstrassCurve.Affine SigmaPeriods
variable {D K : Type} [Field D] [NormedField K] [CharZero K] [Algebra D K] [DecidableEq K] [Algebra K ℂ]
  (W : WeierstrassCurve.Affine D)
theorem pointShiftInitial (Λ : PeriodPair) {S ζ : ℂ → ℂ}
    (u : ℂ →+ Point ((W.baseChange K).baseChange ℂ))
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = Point.some (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (zeroes : ∀ w, S w = 0 ↔ u w = 0) (onto : Function.Surjective u)
    (Q : Point (W.baseChange K)) (hQ : Q ≠ 0) (b : K) :
    ∃ z t, S z ≠ 0 ∧ algebraMap K ℂ (gridAffineX W Q) = Λ.weierstrassP z ∧
      algebraMap K ℂ (gridAffineY W Q) = Λ.derivWeierstrassP z ∧ algebraMap K ℂ b = t - ζ z := by
  obtain ⟨z,he⟩ := onto (complexPointEmbedding W K Q)
  obtain ⟨hs,hx,hy⟩ := gridAffineXY W u aff zeroes Q z he hQ
  exact ⟨z,algebraMap K ℂ b + ζ z,hs,hx,hy,(add_sub_cancel_right _ _).symm⟩
theorem shortPointShift (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (u : ℂ →+ Point ((W.baseChange K).baseChange ℂ))
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = Point.some (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (zeroes : ∀ w, S w = 0 ↔ u w = 0) (onto : Function.Surjective u)
    (Q : Point (W.baseChange K)) (hQ : Q ≠ 0) (b g₂ : K)
    (hg : algebraMap K ℂ g₂ = Λ.g₂) (F : PowerSeries K)
    (hf : ShortSeries (PowerSeries.map (algebraMap K ℂ) F) (fun q => q^2 * Λ.weierstrassP q))
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    let x := gridAffineX W Q
    let y := gridAffineY W Q
    let f := algebraMap K ℂ
    let U := PowerSeries.map f (PowerSeries.mk fun n => initialX x y b g₂ n / n.factorial)
    let V := PowerSeries.map f (PowerSeries.mk fun n => initialY x y b g₂ n / n.factorial)
    let B := PowerSeries.map f (C (-2)*ySeries F)
    let G := PowerSeries.map f F
    (X^2*C (f x)-G)^2*(X^2*(U+C (f x))+G) = (X^3*C (f y)-B)^2*C (1/4) ∧
    (X^2*C (f x)-G)*X*(V+C (f y))=(X^3*C (f y)-B)*(C (f x)-U) := by

  obtain ⟨z,t,hs,hx,hy,hb⟩ := pointShiftInitial (ζ := ζ) W Λ u aff zeroes onto Q hQ b
  exact shortInitialShift Λ d simple zero dz t hs (algebraMap K ℂ) F hf
    (gridAffineX W Q) (gridAffineY W Q) b g₂ hg hx hy hb ((W.baseChange K).baseChange ℂ)
    u aff (by simp [h1]) (by simp [h2]) (by simp [h3])
#print axioms pointShiftInitial
#print axioms shortPointShift
end Q484.Height
