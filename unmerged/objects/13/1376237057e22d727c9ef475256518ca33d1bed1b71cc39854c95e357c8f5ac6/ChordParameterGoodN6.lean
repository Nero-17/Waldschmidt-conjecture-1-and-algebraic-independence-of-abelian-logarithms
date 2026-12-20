import Q484.Unnumbered.ParameterGoodN6
namespace Q484.Unnumbered
open Q484.Geometry Module
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm
set_option maxHeartbeats 1200000
theorem chord_parameter_good {K : Type} [Field K] (A : AbelianVariety K)
    (C : A.parameters (Fin 1)) (dim : finrank K (lieSpace A.variety A.origin) = 1)
    (x B D : Lie.localRing A.variety A.origin)
    (eqn : C.germ 0 * D = -(x * B))
    (hx : Lie.augmentation A.variety A.origin x = 0)
    (hb : Lie.augmentation A.variety A.origin B ≠ 0)
    (hz : C.evalK A.origin C.he 0 = 0)
    (haug : Lie.augmentation A.variety A.origin (C.germ 0) = 0)
    (v : lieSpace A.variety A.origin) (hv : germDifferential A.variety A.origin x v ≠ 0) :
    A.goodParameters C := by
  haveI : Module.Finite K (lieSpace A.variety A.origin) :=
    Module.finite_of_finrank_pos (by omega : 0 < finrank K (lieSpace A.variety A.origin))
  let T : lieSpace A.variety A.origin →ₗ[K] (Fin 1 → K) :=
    LinearMap.pi fun i => germDifferential A.variety A.origin (C.germ i)
  have hn : T v 0 ≠ 0 := by
    intro h
    let d : Derivation K (Lie.localRing A.variety A.origin) K := v
    have ht : d (C.germ 0) = 0 := h
    have e := congrArg d eqn
    rw [map_neg, d.leibniz, d.leibniz, ht, smul_zero, add_zero] at e
    change Lie.augmentation A.variety A.origin (C.germ 0) * d D =
      -(Lie.augmentation A.variety A.origin x * d B +
        Lie.augmentation A.variety A.origin B * d x) at e
    rw [haug,hx,zero_mul,zero_mul,zero_add] at e
    exact mul_ne_zero hb hv (neg_eq_zero.mp e.symm)
  have sur : Function.Surjective T := by
    intro f
    refine ⟨(f 0 / T v 0) • v, ?_⟩
    rw [map_smul]
    funext i
    rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hn]
  have hdim : finrank K (lieSpace A.variety A.origin) = finrank K (Fin 1 → K) := by
    rw [dim, Module.finrank_pi, Fintype.card_fin]
  exact ⟨fun i => by rw [Subsingleton.elim i 0]; exact hz,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr sur, sur⟩
#print axioms chord_parameter_good
end Q484.Unnumbered

