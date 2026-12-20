import Q484.HeightFull.RankArchTorusLabelBeta
import Q484.HeightComplex.RankArchDiskLongJet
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

open Q484.Signed.Direct
variable [Algebra L ℂ] [Algebra F ℂ]
include compat h1 h2 h3 h4 h6 in
theorem rankArchTorusLabelPair
    (g₂ : L) (data : MarkedArchClassical Ext e s c g₂)
    (σ : F →ₐ[L] ℂ) (deg : Ext.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ Ext.projection = standardMap A e i)
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a₀ b₀ : L)
    (image : Set.range e = ↑(vectorCubicSet a₀ b₀))
    (card : Nat.card (killedBy N E.Point) = N^2)
    (b : E.Point → F)
    (law : JetModelSlopeLaw E E (AddEquiv.refl (killedBy N E.Point)) b)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    (g : F →+* Cp) [(E.map g).IsElliptic]
    (s4 : g D.a₄ = -(E.map g).c₄/48) (s6 : g D.a₆ = -(E.map g).c₆/864)
    (v : Ext.ambientPoints F) (kill : N • v = 0)
    (Q : D.Point) (proj : aff (Ext.project _ v) = Q) (nz : Q ≠ 0) :
    ∃ U : killedBy N E.Point,
      rankArchDiskLong D g (E.map g) h1 h2 h3 s4 s6 Q = Q484.HeightDisk.jetPointMap E g U.val ∧
      rankArchTorusSectionBeta Ext e s c k v = b U.val := by
  let P : killedBy N (Ext.ambientPoints F) := ⟨v,kill⟩
  have hp : P ≠ 0 := by
    intro h
    have heq : v = 0 := congrArg Subtype.val h
    apply nz
    rw [← proj,heq,map_zero,map_zero]
  let U := (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)).symm
    (rankArchDiskProj Ext e D aff N P)
  refine ⟨U,?_,rankArchTorusLabelBeta Ext e s c k E D h1 h2 h3 h4 h6 aff compat
    g₂ data σ deg hc hs he a₀ b₀ image card b law P hp⟩
  rw [← proj]
  exact rankArchDiskLongJet E D g h1 h2 h3 h4 h6 s4 s6 _
#print axioms rankArchTorusLabelPair
end
end Q484.HeightFull
