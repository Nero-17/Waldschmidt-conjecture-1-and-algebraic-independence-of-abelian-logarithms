import Q484.Curve.StollAffineDerivation
import Q484.Curve.StollDVRDerivation
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField

theorem omegaRegularDerivation [Infinite Pts] [Algebra k C.left.functionField]
    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (dim : topologicalKrullDim C.left ≤ 1)
    (U : C.left.Opens) [Nonempty U] (t : Γ(C.left,U))
    (δ : Derivation k F F) (hδ : δ (C.left.germToFunctionField U t) = 1)
    (S : Set Pts) (hs : S.Finite) :
    ∃ (x : Pts) (hx : pointSupport C x ∈ U) (D : Derivation k (stollStalk C x) (stollStalk C x)),
      x ∉ S ∧ D (C.left.presheaf.germ U _ hx t) = 1 ∧
      ∀ r : stollStalk C x, δ (algebraMap (stollStalk C x) F r) =
        algebraMap (stollStalk C x) F (D r) := by
  obtain ⟨x,hx⟩ := (hs.union ((stoll_open_cofinite C dim U).union
    (stollAffineDerivation C dim δ))).exists_notMem
  have hu : pointSupport C x ∈ U := by
    by_contra h
    exact hx (.inr (.inl h))
  have reg : ∀ r : stollStalk C x, ∃ y : stollStalk C x,
      δ (algebraMap (stollStalk C x) F r) = algebraMap (stollStalk C x) F y :=
    Classical.byContradiction fun h => hx (.inr (.inr h))
  have ht : δ (algebraMap (stollStalk C x) F (C.left.presheaf.germ U _ hu t)) = 1 := by
    rw [C.left.algebraMap_germ_eq_germToFunctionField hu t, hδ]
  obtain ⟨D,hd,he⟩ := stollDVRDerivation δ (C.left.presheaf.germ U _ hu t)
    (ne_of_eq_of_ne ht one_ne_zero) (by simp only [ht,one_mul]; exact reg)
  exact ⟨x,hu,D,fun h => hx (.inl h),hd,by simpa only [ht,one_mul] using he⟩

#print axioms omegaRegularDerivation
end Q484.Unnumbered
