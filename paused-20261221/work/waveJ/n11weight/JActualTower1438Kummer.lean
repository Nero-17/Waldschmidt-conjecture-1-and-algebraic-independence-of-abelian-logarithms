import Q484.Curve.KummerHalf
namespace Q484.Curve
open Module WeierstrassCurve.Affine

noncomputable def tower1438Coordinate {V W U : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Module (ZMod 2) U]
    (G : Submodule (ZMod 2) V) (S : Submodule (ZMod 2) W)
    (norm : S →ₗ[ZMod 2] U) (f : V →ₗ[ZMod 2] W)
    (hS : ∀ x : G, f x.val ∈ S)
    (hzero : ∀ x : G, norm ⟨f x.val, hS x⟩ = 0) :
    G →ₗ[ZMod 2] LinearMap.ker norm :=
  ((f.comp G.subtype).codRestrict S hS).codRestrict
    (LinearMap.ker norm) (fun x => LinearMap.mem_ker.mpr (hzero x))

theorem tower1438Kummer {K U : Type*} [Field K] [CharZero K] [DecidableEq K]
    [AddCommGroup U] [Module (ZMod 2) U]
    (G : Submodule (ZMod 2) (ModTwo (descentCurve K).Point))
    (S : Submodule (ZMod 2) (UnitClasses K))
    (norm : S →ₗ[ZMod 2] U)
    (h₁ : ∀ x : G, kummerFirstModTwo K x.val ∈ S)
    (h₂ : ∀ x : G, kummerSecondModTwo K x.val ∈ S)
    (n₁ : ∀ x : G, norm ⟨kummerFirstModTwo K x.val, h₁ x⟩ = 0)
    (n₂ : ∀ x : G, norm ⟨kummerSecondModTwo K x.val, h₂ x⟩ = 0) :
    Function.Injective
      ((tower1438Coordinate G S norm (kummerFirstModTwo K) h₁ n₁).prod
        (tower1438Coordinate G S norm (kummerSecondModTwo K) h₂ n₂)) := by
  intro x y h
  apply Subtype.ext
  apply kummerJointInjective K
  apply Prod.ext
  · exact congrArg (fun z : LinearMap.ker norm × LinearMap.ker norm => z.1.val.val) h
  · exact congrArg (fun z : LinearMap.ker norm × LinearMap.ker norm => z.2.val.val) h

#print axioms tower1438Kummer
end Q484.Curve
