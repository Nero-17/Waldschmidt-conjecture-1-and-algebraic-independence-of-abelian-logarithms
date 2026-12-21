import Q484.SignedFull.SingleTowerEmbedding83
import Q484.HeightFull.Rank61AllComplexData
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Signed.Direct
open Matrix MvPolynomial MarkedArchClassical
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} 
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed
open Q484.Division Q484.Curve Q484.Main
theorem rank83TowerAnalytic
    {I T : Type} [Fintype T] [DecidableEq T] [Fintype (Col I T)] [DecidableEq (Col I T)]
    (row col : T → I) {H : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, IsEmpty (H i)]
    (hd : E.degree = 1) (c : L) (k : Fin E.degree) (hn : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (g₂ : L) (Wbase : WeierstrassCurve ℚ) (hg₂ : algebraMap ℚ L (Wbase.c₄/12) = g₂)
    (data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e s c g₂)
    (analytic : ∀ σ : L →+* ℂ, letI := σ.toAlgebra
      0 < ((data σ).periods.a / (data σ).periods.b).im ∧
      (data σ).X = FW.wp (data σ).periods ∧
      ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z) :
    ∀ σ : L →+* ℂ, letI := σ.toAlgebra
    let D := data σ
    let U := (twistPeriods D.Λ D.quasi).adjugate
    ∃ hτ : U.det ≠ 0,
    let Ω := canonicalFrame U hτ
    let curve := chosenTowerChart (J:=H) E e s c g₂ D (analytic σ).2.2
    (∀ w : ℂ × ℂ, U *ᵥ periodPair w = periodPair (U.det • Ω.symm w)) ∧
    U.det = 2 * Real.pi * Complex.I ∧ (Ω (1,0)).1 = D.periods.a ∧ (Ω (0,1)).1 = D.periods.b ∧
    (∀ z, curve.S z = 0 → deriv curve.S z ≠ 0) ∧
    (∀ z, curve.S z = 0 → ∃ j, z = FW.period D.periods j) ∧
    ∀ {F : Type} [Field F] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
      {N : ℕ} [NeZero N] (β₀ : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N),
    let coord := chosenTowerCoord (N:=N) (F:=F) E e s c k
    let β := chosenTowerLabel E e β₀
    (∀ v, E.project _ (β.symm v).val.val = (β₀.symm v).val) ∧
    ∀ (ρ : F →ₐ[ℚ] ℂ) (_ : ∀ x : L, ρ (algebraMap L F x) = algebraMap L ℂ x),
      ∃ (β' : killedBy N (killedBy N (E.ambientPoints F)) ≃+ ZMod N × ZMod N)
        (incl : killedBy N (E.ambientPoints F) →+ E.ambientPoints ℂ),
        (∀ v : ℤ × ℤ, incl (β'.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
          D.expV (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N))) ∧
        ρ (algebraMap ℚ F (Wbase.c₄/12)) = curve.g₂ ∧
        (∀ v z t, v ≠ 0 → D.expV (z,t) = incl v →
          curve.S z ≠ 0 ∧ ∀ j : Fin 3, ρ (coord v j) = ![t - curve.ζ z, curve.X z, curve.Y z] j) := by
  intro σ
  letI := σ.toAlgebra
  intro D U
  obtain ⟨ho,hX,hζ⟩ := analytic σ
  obtain ⟨hτ,hp,frame,dt,ha,hb,_⟩ := rank61ActualPeriods row col D
    entry75LegendreGlobal (classicalZetaDerivative_of_dlmf chainSelectDlmf)
    hζ (fun z _ => congrFun hX z) ho
  have valid := rankStopActualChart (J:=H) D hζ
  refine ⟨hτ,frame,dt,ha,hb,valid.1,valid.2,?_⟩
  intro F _ _ _ _ N _ β₀
  have pack := rank83TowerEmbedding (J:=H) E e s c g₂ D k hd hn hs hζ
    (canonicalFrame U hτ) hp Wbase hg₂ β₀
  exact ⟨pack.1,pack.2.2.2⟩
#print axioms rank83TowerAnalytic
end Q484.HeightFull