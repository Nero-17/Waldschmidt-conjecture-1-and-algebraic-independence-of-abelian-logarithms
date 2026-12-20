import Q484.HeightFull.RankArchGeneratedAmbient
import Q484.HeightFull.RankArchGeneratedBase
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
theorem rankArchGeneratedFamily (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {I G : Type} [AddCommGroup G] [CharZero F]
    (N : ℕ) (pos : 0 < N) (π : I → G →+ A.pointsOver F) (Q R : G)
    (hQ : N • Q = R) (b : I → F) (free : ∀ i (m : ℤ), m • π i R = 0 → m = 0) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    ∃ h : I → U →+ E.ambientPoints F,
      (∀ i x, E.project _ (h i x) = π i x.val) ∧
      (∀ i (x : U), x.val = R → rankArchTorusSectionBeta E e s c k (h i x) = b i) ∧
      (∀ i (x r : U), r.val = R → ∃ m : ℤ, N • h i x = m • h i r ∧ N • x.val = m • R) ∧
      (∀ i (x : U), N • x = 0 → π i x.val = 0 → h i x = 0) := by
  intro U
  have nz (i : I) : π i R ≠ 0 := fun eq =>
    one_ne_zero (free i 1 (by rw [eq,smul_zero]))
  choose Y proj val using fun i => rankArchGeneratedBase E e s c g₂ data k σ hc hs (π i R) (nz i) (b i)
  choose h hp hr hm hz using fun i =>
    rankArchGeneratedAmbient E N pos (π i) Q R hQ (free i) (Y i) (proj i)
  refine ⟨h,hp,?_,?_,hz⟩
  · intro i x hx
    rw [hr i x hx,val]
  · intro i x r hr'
    rw [hr i r hr']
    exact hm i x
#print axioms rankArchGeneratedFamily
end
end Q484.HeightFull
