import Q484.SignedFull.DirectPsiWindowTorus
namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.Height.MarkedUnit
noncomputable section
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N d : ℕ} [NeZero N]
    (W₁ : WeierstrassCurve.Affine K) (mark : ∀ i : I, upperMarks i → A₁)
    (φ₁ : A₁ → WeierstrassCurve.Affine.Point (W₁.baseChange F))
    {T : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (T i j)]
    (pr : ∀ i j, T i j →+ A₁) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
    (sec : ∀ i j, A₁ → T i j) (hsec : ∀ i j b, pr i j (sec i j b) = b)
    (lift : ∀ i j, E → T i j)

theorem rankStopSectionTorus (P Q : E) (hQ : N • Q = P)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (e : Fin d ≃ Col I (PairIndex I)) (y : Fin d → ZMod N) (j : PairIndex I) (s : Bool) :
    manyNodeDoubleRows P Q hQ basis β₀ β₁ e
      (rawWindowTorus W₁ mark φ₁ (fun r z _ b => hpMarkedTor pr κ sec hsec lift r z (fun _ => b))) y j s =
    let t := rawWindowRho W₁ mark φ₁ pr κ sec hsec lift j (orbitMarkedPoint Q basis (y ∘ e.symm))
    if s then t else t⁻¹ := by
  have h := rawWindowTorus_true W₁ mark φ₁ pr κ sec hsec lift P Q hQ basis β₀ β₁ e y j
  cases s
  · exact congrArg (fun u : F => u⁻¹) h
  · exact h

theorem rankStopTowerTorus (n : ℕ) (R Q : E) (hQ : N • Q = R)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (e : Fin d ≃ Col I (PairIndex I)) :
    let tor := manyNodeDoubleRows (n • R) (n • Q) (show N • (n • Q) = n • R by rw [smul_comm,hQ])
      basis β β e (rawWindowTorus W₁ mark φ₁
        (fun r z _ b => hpMarkedTor pr κ sec hsec lift r z (fun _ => b)))
    ∀ a j s, tor a j s =
      let y := rawWindowRho W₁ mark φ₁ pr κ sec hsec lift j (orbitMarkedPoint (n • Q) basis (a ∘ e.symm))
      if s then y else y⁻¹ := by
  intro tor a j s
  exact rankStopSectionTorus W₁ mark φ₁ pr κ sec hsec lift (n • R) (n • Q)
    (by rw [smul_comm,hQ]) basis β β e a j s

#print axioms rankStopSectionTorus
#print axioms rankStopTowerTorus
end
end Q484.Signed.Direct
