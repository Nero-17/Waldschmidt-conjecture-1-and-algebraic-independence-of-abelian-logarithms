import Q484.Crystal.ExceptionNeroFirstManyLiftCohomology

namespace Q484.Crystal.NeroFirstCopy
open MulOpposite

theorem firstMarkedPull {K D H S T X Y P Q R : Type}
    [Field K] [Ring D] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (p : Dᵐᵒᵖ →+* Module.End K H) (ζ j : D) (a : Fin 4)
    (β : Fin 4 → R → R) (src : P → R) (dst : Q → R) (q : P → Q)
    (sourceMark : H ≃ₗ[K] S) (targetMark : H ≃ₗ[K] T)
    (sourceComp : S ≃ₗ[K] X) (targetComp : T ≃ₗ[K] Y)
    (special : T →ₗ[K] S) (generic : Y →ₗ[K] X)
    (pull : (P → R) → H →ₗ[K] S)
    (mark : ∀ z, dst (q z) = β a (src z))
    (comp : ∀ z, pull (dst ∘ q) z = special (targetMark z))
    (act : ∀ z, pull (β a ∘ src) z =
      sourceMark (p (op (firstQuotientArrow (2*ζ+1) j a)) z))
    (compare : ∀ t, generic (targetComp t) = sourceComp (special t)) :
    ∀ z, generic ((targetMark.trans targetComp) z) =
      (sourceMark.trans sourceComp) (p (op (firstQuotientArrow (2*ζ+1) j a)) z) := by
  have h : dst ∘ q = β a ∘ src := funext mark
  intro z
  change generic (targetComp (targetMark z)) =
    sourceComp (sourceMark (p (op (firstQuotientArrow (2*ζ+1) j a)) z))
  rw [compare, ← comp, h, act]

#print axioms firstMarkedPull

theorem firstMarkedPullDual {K D H S T X Y P Q R : Type}
    [Field K] [Ring D] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (p : Dᵐᵒᵖ →+* Module.End K H) (ζ j : D) (a : Fin 4)
    (β : Fin 4 → R → R) (src : P → R) (dst : Q → R) (q : P → Q)
    (sourceMark : H ≃ₗ[K] S) (targetMark : H ≃ₗ[K] T)
    (sourceComp : S ≃ₗ[K] X) (targetComp : T ≃ₗ[K] Y)
    (special : T →ₗ[K] S) (generic : Y →ₗ[K] X)
    (pull : (P → R) → H →ₗ[K] S)
    (mark : ∀ z, dst (q z) = β a (src z))
    (comp : ∀ z, pull (dst ∘ q) z = special (targetMark z))
    (act : ∀ z, pull (β a ∘ src) z =
      sourceMark (p (op (firstQuotientArrow (2*ζ+1) j a)) z))
    (dualSpecial : S →ₗ[K] T) (dualGeneric : X →ₗ[K] Y)
    (m : ℕ) (hm : (m : K) ≠ 0)
    (specialDegree : ∀ t, dualSpecial (special t) = (m : K)^2 • t)
    (genericDegree : ∀ x, generic (dualGeneric x) = (m : K)^2 • x)
    (dualCompare : ∀ s, dualGeneric (sourceComp s) = targetComp (dualSpecial s)) :
    ∀ z, generic ((targetMark.trans targetComp) z) =
      (sourceMark.trans sourceComp) (p (op (firstQuotientArrow (2*ζ+1) j a)) z) := by
  apply firstMarkedPull p ζ j a β src dst q sourceMark targetMark sourceComp targetComp
    special generic pull mark comp act
  intro t
  have h := congrArg generic (dualCompare (special t))
  rw [genericDegree, specialDegree, map_smul, map_smul] at h
  have eq := congrArg (fun v : X => ((m : K)^2)⁻¹ • v) h.symm
  simpa only [inv_smul_smul₀ (pow_ne_zero 2 hm)] using eq

#print axioms firstMarkedPullDual
end Q484.Crystal.NeroFirstCopy
