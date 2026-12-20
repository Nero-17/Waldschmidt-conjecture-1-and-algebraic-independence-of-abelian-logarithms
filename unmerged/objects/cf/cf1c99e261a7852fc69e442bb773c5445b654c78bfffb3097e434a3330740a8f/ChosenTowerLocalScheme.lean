import Q484.HeightFull.ChosenTowerLocalTransfer
import Q484.HeightFull.ChosenTowerTransferCoord
import Q484.HeightComplex.RankArchDiskCoord
import Q484.SignedFull.DirectPsiManyGeneratorPoint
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
theorem chosenTowerLocalScheme
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a d : L)
    (image : Set.range e = ↑(vectorCubicSet a d))
    (g₂ : L) (data : MarkedArchClassical Ext e s c g₂)
    (σ : F →ₐ[L] ℂ) (deg : Ext.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ Ext.projection = standardMap A e i)
    (b : D.Point → F)
    (law : JetModelSlopeLaw D E (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)) b) 
    {I K : Type} [LinearOrder I] [Fintype I] [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] {d₀ : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (roots : ZMod N ≃+ killedBy N (Additive Fˣ))
    (τ : F →+* K) (n : ℕ) (z : MarkParam I (PairIndex I) → K)
    (g : F) (series : PowerSeries F) (c₀ t : I → F)
    (ok : (Fin d₀ → ZMod N) → Prop)
    (values : (Fin d₀ → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d₀ → ZMod N) → PairIndex I → Bool → F)
    (h : chosenTowerLocal p ix ((centerRestrict N aff).symm.trans β)
      (psiManyCoord D E (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)) b)
      roots τ n z g series c₀ t ok values tor) :
    chosenTowerLocal p ix (chosenTowerLabel Ext e β) (chosenTowerCoord Ext e s c k)
      roots τ n z g series c₀ t ok values tor := by
  obtain ⟨hl,hb,hx⟩ := chosenTowerTransferCoord Ext e s c k E D h1 h2 h3 h4 h6 aff compat β
    he a d image g₂ data σ deg hc hs b law ix (fun a => ((roots a).val.toMul : F))
  exact chosenTowerLocalTransfer p ix (chosenTowerLabel Ext e β) (chosenTowerCoord Ext e s c k)
    roots τ n z g series c₀ t ok values tor ((centerRestrict N aff).symm.trans β)
    (psiManyCoord D E (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)) b)
    ((killedBy N D.Point).subtype.comp (rankArchDiskProj Ext e D aff N).toAddMonoidHom)
    hl hb hx h

#print axioms chosenTowerLocalScheme
end
end Q484.HeightFull
