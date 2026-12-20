import Q484.HeightFull.Rank61RootPeriods
import Q484.HeightFull.ActionArchOriginal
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
theorem rank61AllComplexData
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (hd : E.degree = 1) (c : Fin E.degree → L) (k : Fin E.degree)
    (hn : c k ≠ 0) (readout : VectorArchReadout e E s c k)
    (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (family : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ;
      ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
        HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) :
    ∃ data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e s (c k) g₂,
    (∀ σ : L →+* ℂ, letI := σ.toAlgebra
      0 < ((data σ).periods.a / (data σ).periods.b).im ∧
      (data σ).X = FW.wp (data σ).periods ∧
      ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z) ∧
    ∀ {F B I : Type} [Field F] [NumberField F] [Algebra L F]
      [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I),
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N), ∀ ρ : F →ₐ[ℚ] ℂ,
    let σ := ρ.toRingHom.comp (algebraMap L F)
    letI := σ.toAlgebra
    let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
    ∃ hτ : U.det ≠ 0,
    let Ω := canonicalFrame U hτ
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
    U.det = twistTau ∧
    ∀ (β' : killedBy N B ≃+ ZMod N × ZMod N) (w : Col I (PairIndex I) → ZMod N),
      let w' := chosenBasisChange β β' (r ρ) w
      (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
      (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
          (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
      ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
      twistTau • markedIncrementMatrix row col x n hn Ω U hτ =
        samplePeriodMatrix I (PairIndex I) U *
          (chosenTransportMatrix row col F).map (eval₂Hom ρ.toRingHom x) := by
  have supply (σ : L →+* ℂ) : letI := σ.toAlgebra
      ∃ d : MarkedArchClassical E e s (c k) g₂,
      0 < (d.periods.a / d.periods.b).im ∧ d.X = FW.wp d.periods ∧
      ∀ z, d.S z ≠ 0 → HasDerivAt d.ζ (-d.X z) z := by
    letI := σ.toAlgebra
    letI := markedArchElliptic g₂ g₃
    obtain ⟨a,norm⟩ := vectorArchNormalizedAt (A:=A) e (markedShort g₂ g₃)
      (vectorArchShortElliptic g₂ g₃) family
    obtain ⟨d,ho,hX,_,_,_,hζ,_⟩ := markedArchOrientedShared E e he s hd c k hn readout
      g₂ g₃ image a norm
    exact ⟨d,ho,hX,hζ⟩
  refine ⟨fun σ => Classical.choose (supply σ),fun σ => Classical.choose_spec (supply σ),?_⟩
  intro F B I _ _ _ _ _ _ _ _ _ N _ root β row col
  obtain ⟨r,hr⟩ := rank61JointRootColumns (I:=I) root β
  refine ⟨r,?_⟩
  intro ρ σ
  letI := σ.toAlgebra
  let ρL : F →ₐ[L] ℂ := { ρ.toRingHom with commutes' := fun _ => rfl }
  obtain ⟨ho,hX,hζ⟩ := Classical.choose_spec (supply σ)
  obtain ⟨hτ,hv,_,dt,_,_,inc⟩ := rank61ActualPeriods row col (Classical.choose (supply σ))
    entry75LegendreGlobal (classicalZetaDerivative_of_dlmf chainSelectDlmf)
    hζ (fun z _ => congrFun hX z) ho
  refine ⟨hτ,hv,dt,?_⟩
  intro β' w
  exact ⟨(hr ρ β' w).1,(hr ρ β' w).2,inc ρL⟩

#print axioms rank61AllComplexData
end Q484.HeightFull
