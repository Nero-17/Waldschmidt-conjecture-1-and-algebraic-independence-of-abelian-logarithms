import Q484.HeightFull.RankArchTorusSectionAxis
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
theorem rankArchTorusSectionZero
    (out : (0 : A.pointsOver F).toMul.left (⊥ : PrimeSpectrum F) ∉ e ⁻¹ᵁ U L 2) :
    rankArchTorusSectionBeta E e s c k (0 : E.ambientPoints F) = 0 := by
  unfold rankArchTorusSectionBeta
  simp only [map_zero,dif_neg out]

include data σ in
theorem rankArchGeneratedAxis (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {G B : Type} [AddCommGroup G] [AddCommGroup B] {N : ℕ}
    (π : G →+ A.pointsOver F) (φ : A.pointsOver F ≃+ B)
    (R Q : G) (hQ : N • Q = R) (free : ∀ m : ℤ, m • π R = 0 → m = 0)
    (h : ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G) →+ E.ambientPoints F)
    (proj : ∀ x, E.project _ (h x) = π x.val)
    (kill : ∀ x, N • x = 0 → π x.val = 0 → h x = 0)
    (b : E.ambientPoints F → F) (zero : b 0 = 0)
    (read : ∀ x, E.project _ x ≠ 0 → b x = rankArchTorusSectionBeta E e s c k x) :
    ∀ x y, φ (E.project _ (h x)) = 0 ∨ φ (E.project _ (h y)) = 0 ∨
      φ (E.project _ (h x)) + φ (E.project _ (h y)) = 0 →
      b (h (x+y)) = b (h x) + b (h y) := by
  have nt : ∀ m : ℤ, m • (N • π Q) = 0 → m = 0 := by
    rwa [← map_nsmul,hQ]
  have ker := rankArchVectorKernel Q π nt _ le_rfl h kill
  let P := φ.toAddMonoidHom.comp ((E.project _).comp h)
  refine rankArchVectorAxis P h (by
    intro x hx
    apply ker
    rw [← proj x]
    exact (map_eq_zero_iff φ φ.injective).mp hx) b zero ?_
  · intro x hx
    have hn : E.project _ (h x) ≠ 0 := fun he => hx (by
      change φ (E.project _ (h x)) = 0
      rw [he,map_zero])
    rw [read _ (by rw [map_neg]; exact neg_ne_zero.mpr hn),read _ hn,
      rankArchTorusSectionOdd E e s c g₂ data k σ deg hc hs _ hn]
#print axioms rankArchTorusSectionZero
#print axioms rankArchGeneratedAxis
end
end Q484.HeightFull

