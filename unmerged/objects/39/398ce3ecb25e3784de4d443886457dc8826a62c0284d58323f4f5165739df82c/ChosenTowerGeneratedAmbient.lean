import Q484.HeightFull.ChosenTowerGeneratedCoord
import Q484.HeightFull.ChosenTowerLocalAmbient
import Q484.HeightComplex.RankArchDiskBetti
import Q484.HeightFull.ChosenTowerCoordRigid
import Q484.HeightFull.ChosenTowerCoordSlope
import Q484.HeightFull.RankArchTorusSectionRead
import Q484.HeightFull.HValueJetSplit
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
open Q484.Crystal Q484.CrystalFull Q484.Main
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Field F] [Algebra L F] [CharZero F]
    [DecidableEq F] {A : AbelianVariety L} (Ext : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ Ext.total) (c : L)
    (k : Fin Ext.degree) {N : ℕ} [NeZero N]
    (E D : WeierstrassCurve.Affine F) [E.IsElliptic] [D.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
    (aff : A.pointsOver F ≃+ D.Point)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])

open Q484.Signed.Direct Q484.Upper Q484.HeightDisk Q484.Readout Q484.Division Q484.Scales
variable [Algebra L ℂ]
include compat h1 h2 h3 h4 h6 in
theorem chosenTowerGeneratedAmbient
    (g₂ : L) (data : MarkedArchClassical Ext e s c g₂)
    (σ : F →ₐ[L] ℂ) (deg : Ext.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ Ext.projection = standardMap A e i)
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a₀ b₀ : L)
    (image : Set.range e = ↑(vectorCubicSet a₀ b₀))
    (coords : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (b : E.Point → F)
    (law : JetModelSlopeLaw E E (AddEquiv.refl (killedBy N E.Point)) b)
    {I K : Type} [LinearOrder I] [Fintype I] [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] K]
    (perm : Fin d ≃ Col I (PairIndex I))
    (root : ZMod N ≃+ killedBy N (Additive Fˣ)) (τ : F →+* K) (n : ℕ)
    (params : MarkParam I (PairIndex I) → K) (g : F) (series : PowerSeries F)
    (c₁ t₁ : I → F) (ok : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d → ZMod N) → PairIndex I → Bool → F)
    (h : chosenTowerLocal prime perm coords
      (psiManyCoord E E (AddEquiv.refl (killedBy N E.Point)) b ∘
        (aff.trans (gridModelEquiv E D h1 h2 h3 h4 h6).symm))
      root τ n params g series c₁ t₁ ok values tor) :
    chosenTowerLocal prime perm (chosenTowerLabel Ext e coords) (chosenTowerCoord Ext e s c k)
      root τ n params g series c₁ t₁ ok values tor :=
  chosenTowerLocalAmbientOfEq Ext e s c k coords prime perm root τ n params g series c₁ t₁ ok values tor
    _ (chosenTowerGeneratedCoord Ext e s c k E D h1 h2 h3 h4 h6 aff compat g₂ data σ deg hc hs
      he a₀ b₀ image coords b law) h
#print axioms chosenTowerGeneratedAmbient
end
end Q484.HeightFull
