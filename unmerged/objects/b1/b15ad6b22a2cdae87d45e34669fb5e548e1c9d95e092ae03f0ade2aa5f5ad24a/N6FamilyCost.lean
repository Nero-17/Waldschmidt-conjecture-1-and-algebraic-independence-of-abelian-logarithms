import Q484.HeightFull.N6Family
import Q484.HeightFull.ActionBostAll
import Q484.HeightFull.MarkedArchNormalizedAt
import Q484.HeightFull.MarkedArchOrientedShared
import Q484.HeightFull.MarkedArchSelected
import Q484.HeightFull.VectorArchOne
import Q484.HeightFull.ActionBostSelect
import Q484.HeightFull.VectorArchShort
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.AddGraph Q484.Height.MarkedProjection Q484.Crystal Q484.Division Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
    [GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)] [IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)]
    [Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom] [GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom]


open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed Q484.JointCrystal Q484.Signed.Direct Matrix MvPolynomial MarkedArchClassical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
theorem n6FamilyCost :
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆
    ∃ closed : IsClosedImmersion e, letI := closed; e ≫ projection (Fin 3) K = A.variety.hom ∧
    ∀ (_ : ActionBostClass A)
      (family : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ; ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
         HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z),
      ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 ∧
      VectorAffineModel (A:=A) e ![0,0,0,((markedShort g₂ g₃)).a₄,((markedShort g₂ g₃)).a₆] ∧
      ∃ (t : ∀ k, standardObject A e k ⟶ E.total) (c : Fin E.degree → K) (k : Fin E.degree),
        (∀ i, t i ≫ E.projection = standardMap A e i) ∧ c k ≠ 0 ∧
        VectorArchReadout e E t c k ∧
    ∃ data : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e t (c k) g₂,
    (∀ σ : K →+* ℂ, letI := σ.toAlgebra
      0 < ((data σ).periods.a / (data σ).periods.b).im ∧
      (data σ).X = FW.wp (data σ).periods ∧
      ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z) ∧
    ∀ {F B I : Type} [Field F] [NumberField F] [Algebra K F]
      [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [DecidableEq (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I),
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N), ∀ ρ : F →ₐ[ℚ] ℂ,
    let σ := ρ.toRingHom.comp (algebraMap K F)
    letI := σ.toAlgebra
    let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
    ∃ hτ : U.det ≠ 0,
    let Ω := canonicalFrame U hτ
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
    U.det = twistTau ∧
    (∀ {d : ℕ} (e₁ : Fin d ≃ SingleCol I (PairIndex I))
      (π : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
      (β' : killedBy N B ≃+ ZMod N × ZMod N) (t : Multiplicative (Fin d → ZMod N)),
      let w := ((π t).toAdd ∘ e₁.symm) ∘ collapseCol
      let w' := chosenBasisChange β β' (r ρ) w
      (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
      ((∀ i, chosenGeneratorBase β' w' i ≠ 0) ↔ (∀ i, chosenGeneratorBase β w i ≠ 0)) ∧
      (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
          (2 * Real.pi * Complex.I / (N:ℂ))))) ∧
      ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
      let M := singleMatrix (markedIncrementMatrix row col x n hn Ω U hτ)
      IsUnit M ∧ twistTau • M =
        singleMatrix (samplePeriodMatrix I (PairIndex I) U) *
          (singleTransport row col F).map (eval₂Hom ρ.toRingHom x) := by
  intro A e
  obtain ⟨closed,he,produce⟩ := actionBostAll g₂ g₃
  letI : IsClosedImmersion e := closed
  refine ⟨closed,he,?_⟩
  intro classification family
  obtain ⟨E,hu,hd,model,t,c,k,ht,hn,readout,_⟩ :=
    produce classification (vectorArchNormalizedInputs (A:=A) e (markedShort g₂ g₃)
      (vectorArchShortElliptic g₂ g₃) family)
  have image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) :=
    (vectorCubicClosed _ _).2.2.1
  exact ⟨E,hu,hd,model,t,c,k,ht,hn,readout,
    n6Family (E:=E) (e:=e) (s:=t) he hd c k hn readout g₂ g₃ image family⟩
#print axioms n6FamilyCost
end Q484.HeightFull

