import JEnd48Projection
import JEnd48Upper
import JEnd48Lower
import JEnd48Norm
import JEnd48Trace

namespace Q484.End48
open Module

theorem descent_rank_difference {V B L M U R W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup B] [Module (ZMod 2) B] [FiniteDimensional (ZMod 2) B]
    [AddCommGroup L] [Module (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
    [AddCommGroup M] [Module (ZMod 2) M] [FiniteDimensional (ZMod 2) M]
    [AddCommGroup U] [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) U]
    [AddCommGroup R] [Module (ZMod 2) R]
    [AddCommGroup W] [Module (ZMod 2) W]
    (tr : V →ₗ[ZMod 2] B) (i : B →ₗ[ZMod 2] V)
    (tl : L →ₗ[ZMod 2] M) (j : M →ₗ[ZMod 2] L)
    (loc : V →ₗ[ZMod 2] L) (base : B →ₗ[ZMod 2] M)
    (hs : Function.RightInverse i tr) (hl : Function.RightInverse j tl)
    (ct : ∀ x, base (tr x) = tl (loc x))
    (ci : ∀ x, loc (i x) = j (base x))
    {r s : ℕ} (hv : finrank (ZMod 2) V = r + 2)
    (hb : finrank (ZMod 2) B = s + 2)
    (hd : finrank (ZMod 2) L = 7) (hm : finrank (ZMod 2) M = 3)
    (N : U →ₗ[ZMod 2] R) (hu : finrank (ZMod 2) U ≤ 4)
    (generators : Fin 2 → U)
    (hg : LinearIndependent (ZMod 2) (fun a => N (generators a)))
    (units : LinearMap.ker N →ₗ[ZMod 2] W)
    (u : Fin 2 → LinearMap.ker N)
    (hi : LinearIndependent (ZMod 2) (fun a => units (u a)))
    (T : LinearMap.ker tl ≃ₗ[ZMod 2] LinearMap.ker tl)
    (hT : T ^ 5 = 1)
    (ht : ∀ x, x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0)
    (p q : LinearMap.ker tl →ₗ[ZMod 2] W)
    (stable : ∀ x, p x = 0 → p (T x) = 0) (hp : p ≠ 0)
    (d : LinearMap.ker tr →ₗ[ZMod 2] LinearMap.ker N × LinearMap.ker N)
    (hinj : Function.Injective d)
    (c₁ : ∀ x : LinearMap.ker tr, p ⟨loc x, by
      rw [LinearMap.mem_ker, ← ct, LinearMap.mem_ker.mp x.property, map_zero]⟩ = units (d x).1)
    (c₂ : ∀ x : LinearMap.ker tr, q ⟨loc x, by
      rw [LinearMap.mem_ker, ← ct, LinearMap.mem_ker.mp x.property, map_zero]⟩ = units (d x).2)
    (v : Fin 2 → V) (hz : ∀ a, tl (loc (v a)) = 0)
    (hind : LinearIndependent (ZMod 2) (loc ∘ v)) :
    r - s = 2 := by
  let k := (loc.comp (LinearMap.ker tr).subtype).codRestrict (LinearMap.ker tl)
    (fun x => by
      change loc x.val ∈ LinearMap.ker tl
      rw [LinearMap.mem_ker, ← ct, LinearMap.mem_ker.mp x.property, map_zero])
  have hp' := local_first_injective T hT ht p stable (local_trace_dim tl j hl hd hm) hp
  have hi' := norm_kernel_localization_injective N hu generators hg units u hi
  have h := firstCoordinate_injective d k units p q hinj hi' hp' c₁ c₂
  rw [← split_trace_dim tr i hs hv hb]
  exact le_antisymm
    ((LinearMap.finrank_le_finrank_of_injective h).trans (norm_kernel_rank_le_two N hu generators hg))
    (traceKernel_finrank_lower tr i tl j loc base hs ct ci v hz hind)

#print axioms descent_rank_difference
end Q484.End48
