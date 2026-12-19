import Q484.Curve.TraceCharts

namespace Q484.Unnumbered
open Q484.Geometry Module
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm
set_option maxHeartbeats 1500000

theorem cubic_parameter_good {K : Type} [Field K] (A : AbelianVariety K)
    (C : A.parameters (Fin 1)) (dim : finrank K (lieSpace A.variety A.origin) = 1)
    (w : Lie.localRing A.variety A.origin)
    (gen : ∀ a : Lie.localRing A.variety A.origin,
      ∃ (c : K) (r s : Lie.localRing A.variety A.origin),
        a = Lie.constants A.variety A.origin c + r * C.germ 0 + s * w)
    (eqn : w = C.germ 0 ^ 3 - C.germ 0 * w ^ 2)
    (hz : C.evalK A.origin C.he 0 = 0)
    (haug : Lie.augmentation A.variety A.origin (C.germ 0) = 0) :
    A.goodParameters C := by
  haveI : Module.Finite K (lieSpace A.variety A.origin) :=
    Module.finite_of_finrank_pos (by omega : 0 < finrank K (lieSpace A.variety A.origin))
  let T : lieSpace A.variety A.origin →ₗ[K] (Fin 1 → K) :=
    LinearMap.pi fun i => germDifferential A.variety A.origin (C.germ i)
  have hin : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro v hv
    let d : Derivation K (Lie.localRing A.variety A.origin) K := v
    have ht : d (C.germ 0) = 0 := congrFun hv 0
    have van (a : Lie.localRing A.variety A.origin) : d (a * C.germ 0) = 0 := by
      rw [d.leibniz, ht, smul_zero, zero_add]
      change Lie.augmentation A.variety A.origin (C.germ 0) * d a = 0
      rw [haug, zero_mul]
    change d = 0
    ext a
    obtain ⟨c,r,s,ha⟩ := gen a
    have he : a = algebraMap K (Lie.localRing A.variety A.origin) c +
        (r + s * (C.germ 0 ^ 2 - w ^ 2)) * C.germ 0 := by
      change a = Lie.constants A.variety A.origin c + _
      linear_combination ha + s * eqn
    change d a = 0
    rw [he, map_add, d.map_algebraMap, van, zero_add]
  have hdim : finrank K (lieSpace A.variety A.origin) = finrank K (Fin 1 → K) := by
    rw [dim, Module.finrank_pi, Fintype.card_fin]
  exact ⟨fun i => by rw [Subsingleton.elim i 0]; exact hz,
    hin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hin⟩

#print axioms cubic_parameter_good
end Q484.Unnumbered
