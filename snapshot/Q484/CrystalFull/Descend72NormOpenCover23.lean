import Q484.CrystalFull.Descend72NormCoverN7
import Q484.CrystalFull.Descend72NormClosed23

open CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
universe u

theorem descend72NormOpenCover23 {R : Type u} [CommRing R] [IsLocalRing R]
    {E : Scheme.{u}} (f : E ⟶ Spec (CommRingCat.of R)) [IsProper f]
    {k G B : Type*} [Field k] [IsAlgClosed k] [Infinite k]
    [AddGroup G] [CommRing B] [Algebra k B] [FiniteDimensional k B]
    (H : AddSubgroup G) [Finite H] (Y Z : G → k) (y z : G → B)
    (zeroZ : ∀ p, Z p = 0 → p = 0) (atInfinity : Y 0 ≠ 0)
    (eval : ∀ p (φ : B →ₐ[k] k), ∃ q ∈ H, ∃ u : k, u ≠ 0 ∧
      φ (y p) = u * Y (p + q) ∧ φ (z p) = u * Z (p + q))
    (U V W : k → TopologicalSpace.Opens E)
    (mark : ∀ x : E, f x = IsLocalRing.closedPoint R →
      IsClosed ({x} : Set E) → ∃ p : G, ∀ b : k,
        (LinearMap.det (Algebra.lmul k B (z p)) ≠ 0 → x ∈ U b) ∧
        (LinearMap.det (Algebra.lmul k B (y p + algebraMap k B b * z p)) ≠ 0 →
          x ∈ V b ∨ x ∈ W b)) :
    ∃ b : k, ∀ x : E, x ∈ U b ∨ x ∈ V b ∨ x ∈ W b := by
  obtain ⟨b, hb⟩ := descend72NormCoverN7 H Y Z y z zeroZ atInfinity eval
  refine ⟨b, Q484.Crystal.descend72NormClosed23 f (U b) (V b) (W b) ?_⟩
  intro x hx hc
  obtain ⟨p, hp⟩ := mark x hx hc
  exact (hb p).imp (hp b).1 (hp b).2

#print axioms descend72NormOpenCover23
end Q484.CrystalFull
