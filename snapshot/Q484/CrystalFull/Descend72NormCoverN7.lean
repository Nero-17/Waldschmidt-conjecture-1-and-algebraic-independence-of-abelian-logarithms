import Q484.CrystalFull.Descend72NormAvoidN7
import Q484.CrystalFull.Descend72NormUnitN7

namespace Q484.CrystalFull

/-- A trivialization on a translated finite kernel may rescale both coordinates
at a geometric point. No reducedness assumption on the kernel algebra is needed. -/
theorem descend72NormCoverN7 {k G B : Type*} [Field k] [IsAlgClosed k] [Infinite k]
    [AddGroup G] [CommRing B] [Algebra k B] [FiniteDimensional k B]
    (H : AddSubgroup G) [Finite H] (Y Z : G → k) (y z : G → B)
    (zeroZ : ∀ p, Z p = 0 → p = 0)
    (atInfinity : Y 0 ≠ 0)
    (eval : ∀ p (φ : B →ₐ[k] k), ∃ q ∈ H, ∃ u : k, u ≠ 0 ∧
      φ (y p) = u * Y (p + q) ∧ φ (z p) = u * Z (p + q)) :
    ∃ b : k, ∀ p : G,
      LinearMap.det (Algebra.lmul k B (z p)) ≠ 0 ∨
      LinearMap.det (Algebra.lmul k B (y p + algebraMap k B b * z p)) ≠ 0 := by
  obtain ⟨b,hb⟩ := descend72NormAvoidKernelN7 H Y Z (fun p _ hz => by
    rw [zeroZ p hz]
    exact atInfinity)
  refine ⟨b, fun p => ?_⟩
  by_cases hp : p ∈ H
  · right
    apply descend72NormDetN7
    intro φ
    obtain ⟨q,hq,u,hu,hy,hz⟩ := eval p φ
    rw [map_add, map_mul, φ.commutes, hy, hz]
    change u * Y (p + q) + b * (u * Z (p + q)) ≠ 0
    rw [mul_left_comm b u, ← mul_add]
    exact mul_ne_zero hu (hb p hp q hq)
  · left
    apply descend72NormDetN7
    intro φ
    obtain ⟨q,hq,u,hu,_,hz⟩ := eval p φ
    rw [hz]
    refine mul_ne_zero hu (fun h => hp ?_)
    rw [eq_neg_of_add_eq_zero_left (zeroZ _ h)]
    exact H.neg_mem hq

#print axioms descend72NormCoverN7
end Q484.CrystalFull
