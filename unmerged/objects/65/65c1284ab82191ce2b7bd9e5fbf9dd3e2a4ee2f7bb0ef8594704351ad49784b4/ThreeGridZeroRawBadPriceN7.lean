import Q484.MixedSlots.ThreeGridZeroRawClearN7
import Q484.MixedSlots.ThreeGridZeroBadScaleN7
import Q484.MixedSlots.ThreeGridZeroRawTransferN7
import Q484.Smooth.Ideal

namespace Q484.MixedSlots
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.ChartPhysical MvPolynomial
open Q484.CrystalFull
open scoped Classical NumberField
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem threeGridZeroRawBadPriceN7 {K L Ω G ι V σ : Type} [Field K] [NumberField K]
    [Field L] [Algebra L K] [Fintype ι] [Fintype V] [Fintype σ] [DecidableEq G]
    {d : ℕ} (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L)
    (c : ι → σ) (P W : σ → Polynomial K) (u : K) (z : G → ι × Fin 3 → K)
    (n N deg : ℕ) (hn : 0 < n) (hN : 0 < N) (cost : ℝ)
    (prime : ℕ) [Fact prime.Prime] {A : Type} {E : A → Type}
    [∀ v, NormedField (E v)] [∀ v, IsUltrametricDist (E v)] [∀ v, NormedAlgebra ℚ_[prime] (E v)]
    (embed : ∀ v, K →+* E v) (point : ∀ v, V → E v)
    (perm : A → Equiv.Perm (JetIndex d J × G))
    {R H : ℝ} {D : ℕ} (hx : ∀ v a, ‖point v a‖ ≤ R)
    (price : Real.log ((n*(12*N^4)^deg:ℕ):ℝ) + D * Real.log (max 1 R) ≤ H * Real.log 2) :
    let den : ℕ := n*(12*N^4)^deg
    let values := fun y (i : ι × Fin 3) => z y (i.1, (![2,0,1] : Fin 3 → Fin 3) i.2)
    let p := fun t a => threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a
    let raw := fun t => productJet J (fun y a =>
      MvPolynomial.map (eval₂Hom (algebraMap L K) (values y)) (p t a))
    let out := fun s y => eval (z y)
      (jetManyTransport c P W (threeGridZeroRawF J r₁ r₂ g₂ q s) u 0)
    (∀ s y, IdealClears (Ideal.span {(den : 𝓞 K)}) (out s y)) →
    jointEnvelope (fun x => ∃ y s, out s y = x) cost →
    (∀ t i j, (raw t i j).totalDegree ≤ D) →
    jointEnvelope (fun x => ∃ t i j m, (raw t i j).coeff m = x) cost ∧
    ∀ v t i j, ‖(((waveShear (perm v) (raw t)).map (MvPolynomial.map (embed v))).map
      (eval (point v))) i j‖ ≤ (2 : ℝ)^H := by
  intro den values p raw out clear joint hd
  obtain ⟨hc,hj⟩ := threeGridZeroRawClearN7 J r₁ r₂ g₂ q c P W u z den cost clear joint
  exact ⟨hj,Q484.Crystal.NeroFirstCopy.threeGridZeroBadScaleClearN7 prime embed point perm
    raw n N deg hn hN hx hc hd price⟩

#print axioms threeGridZeroRawBadPriceN7
end Q484.MixedSlots
