import Q484.HeightFull.RankArchGeneratedAxis
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)

variable (k : Fin E.degree) (σ : F →ₐ[L] ℂ)
include data σ in
theorem rankArchGeneratedRowAxis (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {G B : Type} [AddCommGroup G] [AddCommGroup B] {N : ℕ}
    (π : G →+ A.pointsOver F) (φ : A.pointsOver F ≃+ B)
    (R Q : G) (hQ : N • Q = R) (free : ∀ m : ℤ, m • π R = 0 → m = 0)
    (h : ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G) →+ E.ambientPoints F)
    (proj : ∀ x, E.project _ (h x) = π x.val)
    (kill : ∀ x, N • x = 0 → π x.val = 0 → h x = 0)
    (out : (0 : A.pointsOver F).toMul.left (⊥ : PrimeSpectrum F) ∉ e ⁻¹ᵁ U L 2) :
    let β := fun x => rankArchTorusSectionBeta E e s c k (h x)
    ∀ x y, φ (E.project _ (h x)) = 0 ∨ φ (E.project _ (h y)) = 0 ∨
      φ (E.project _ (h x)) + φ (E.project _ (h y)) = 0 →
      β (x+y) = β x + β y :=
  rankArchGeneratedAxis E e s c g₂ data k σ deg hc hs π φ R Q hQ free h proj kill
    (rankArchTorusSectionBeta E e s c k) (rankArchTorusSectionZero E e s c k out) (fun _ _ => rfl)

#print axioms rankArchGeneratedRowAxis
end
end Q484.HeightFull
