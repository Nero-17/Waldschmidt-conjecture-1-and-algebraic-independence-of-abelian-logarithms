import Q484.CrystalFull.Descend72NormFiniteAvoid23
import Q484.CrystalFull.Descend72NormOpenCover23

open CategoryTheory AlgebraicGeometry IsLocalRing
namespace Q484.CrystalFull
universe u

theorem descend72NormAvoidDet23 {R : Type u} [CommRing R] [IsLocalRing R]
    {E : Scheme.{u}} (f : E ⟶ Spec (CommRingCat.of R)) [IsProper f]
    {k G B : Type*} [Field k] [IsAlgClosed k] [AddGroup G]
    [CommRing B] [Algebra k B] [FiniteDimensional k B]
    (ι : ResidueField R →+* k) [Fintype (ResidueField R)]
    (H : AddSubgroup G) [Fintype H]
    (large : Fintype.card H - 1 < Fintype.card (ResidueField R))
    (Y Z : G → k) (y z : G → B)
    (zeroZ : ∀ p, Z p = 0 → p = 0) (infty : Z 0 = 0) (unit : Y 0 ≠ 0)
    (eval : ∀ p (φ : B →ₐ[k] k), ∃ q ∈ H, ∃ u : k, u ≠ 0 ∧
      φ (y p) = u * Y (p + q) ∧ φ (z p) = u * Z (p + q))
    (U V W : R → TopologicalSpace.Opens E)
    (mark : ∀ x : E, f x = closedPoint R →
      IsClosed ({x} : Set E) → ∃ p : G, ∀ β : R,
        (LinearMap.det (Algebra.lmul k B (z p)) ≠ 0 → x ∈ U β) ∧
        (LinearMap.det (Algebra.lmul k B
          (y p + algebraMap k B (ι (residue R β)) * z p)) ≠ 0 → x ∈ W β)) :
    ∃ β : R, (∀ p : G, LinearMap.det (Algebra.lmul k B (z p)) ≠ 0 ∨
        LinearMap.det (Algebra.lmul k B
          (y p + algebraMap k B (ι (residue R β)) * z p)) ≠ 0) ∧
      ∀ x : E, x ∈ U β ∨ x ∈ V β ∨ x ∈ W β := by
  obtain ⟨β, hb⟩ := descend72NormFiniteAvoid23 ι H large Y Z zeroZ infty unit
  have cover (p : G) : LinearMap.det (Algebra.lmul k B (z p)) ≠ 0 ∨
      LinearMap.det (Algebra.lmul k B
        (y p + algebraMap k B (ι (residue R β)) * z p)) ≠ 0 := by
    by_cases hp : p ∈ H
    · right
      apply descend72NormDetN7
      intro φ
      obtain ⟨q,hq,u,hu,hy,hz⟩ := eval p φ
      rw [map_add, map_mul, φ.commutes, hy, hz]
      change u * Y (p + q) + ι (residue R β) * (u * Z (p + q)) ≠ 0
      rw [mul_left_comm (ι (residue R β)) u, ← mul_add]
      exact mul_ne_zero hu (hb p hp q hq)
    · left
      apply descend72NormDetN7
      intro φ
      obtain ⟨q,hq,u,hu,_,hz⟩ := eval p φ
      rw [hz]
      refine mul_ne_zero hu (fun h => hp ?_)
      rw [eq_neg_of_add_eq_zero_left (zeroZ _ h)]
      exact H.neg_mem hq
  refine ⟨β, cover, Q484.Crystal.descend72NormClosed23 f (U β) (V β) (W β) ?_⟩
  intro x hx hc
  obtain ⟨p, hp⟩ := mark x hx hc
  exact (cover p).imp (hp β).1 (fun h => Or.inr ((hp β).2 h))

#print axioms descend72NormAvoidDet23
end Q484.CrystalFull
