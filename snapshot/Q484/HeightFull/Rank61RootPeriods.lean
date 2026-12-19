import Q484.HeightFull.Rank61JointPeriods
import Q484.HeightFull.Rank61JointRoot
import Q484.JointCrystal.Entry75LegendreGlobal
import Q484.SingleCrystal.ChainSelectDlmf

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Signed.Direct
open Matrix MvPolynomial MarkedArchClassical
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed
theorem rank61RootPeriods {F B I : Type} [Field F] [NumberField F] [Algebra L F]
    [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (row col : PairIndex I → I)
    (data : MarkedArchClassical E e s c g₂)
    (horient : 0 < (data.periods.a / data.periods.b).im)
    (wp : data.X = FW.wp data.periods)
    (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) :
    let U := (twistPeriods data.Λ data.quasi).adjugate
    ∃ (hτ : U.det ≠ 0) (r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N)),
    let Ω := canonicalFrame U hτ
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = (data.Λ v,data.quasi v)) ∧
    U.det = twistTau ∧
    ∀ (ρ : F →ₐ[L] ℂ) (β' : killedBy N B ≃+ ZMod N × ZMod N)
      (w : Col I (PairIndex I) → ZMod N),
      let w' := chosenBasisChange β β' (r (ρ.restrictScalars ℚ)) w
      (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
      (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
          (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
      ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
      twistTau • markedIncrementMatrix row col x n hn Ω U hτ =
        samplePeriodMatrix I (PairIndex I) U *
          (chosenTransportMatrix row col F).map (eval₂Hom ρ.toRingHom x) := by
  intro U
  obtain ⟨hτ,hv,_,dt,_,_,inc⟩ := rank61ActualPeriods row col data entry75LegendreGlobal
    (classicalZetaDerivative_of_dlmf chainSelectDlmf) hζ (fun z _ => congrFun wp z) horient
  obtain ⟨r,hr⟩ := rank61JointRootColumns (I:=I) root β
  refine ⟨hτ,r,hv,dt,?_⟩
  intro ρ β' w
  exact ⟨(hr (ρ.restrictScalars ℚ) β' w).1,(hr (ρ.restrictScalars ℚ) β' w).2,inc ρ⟩

#print axioms rank61RootPeriods
end Q484.HeightFull