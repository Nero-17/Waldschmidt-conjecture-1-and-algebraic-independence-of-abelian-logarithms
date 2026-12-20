import Q484.Crystal.ExceptionNeroFirstVeluClassJoint
import Q484.Crystal.ExceptionNeroSpecialN7JointLift23
open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
open Module
variable {k F E T : Type} [Field k] [Field F] [CharZero F]
    [AddCommGroup E] [Module k E] [AddCommGroup T] [Module k T]
    {K : Type*} [Field K] [CharZero K] [Algebra k K]
universe u v
theorem specialN7JointMatrix23 {H : Type*} [Fintype H] [Zero H] [DecidableEq H]
    (D : Derivation k K K) (A B x y a target : K) (u v translated : H → K)
    (ha : a ≠ 0) (da : D a = 0)
    (hx : y^2 = 4*x^3-A*x-B) (dx : D x = y) (dy : D y = 6*x^2-A/2)
    (hu : ∀ i, i ≠ 0 → v i ^ 2 = 4*u i ^ 3-A*u i-B)
    (sep : ∀ i, i ≠ 0 → x ≠ u i)
    (du : ∀ i, i ≠ 0 → D (u i) = 0) (dv : ∀ i, i ≠ 0 → D (v i) = 0)
    (origin : translated 0 = x)
    (add : ∀ i, i ≠ 0 → translated i = ((y-v i)/(2*(x-u i)))^2 - x - u i)
    (trace : target = ((∑ i, translated i) - ∑ i ∈ Finset.univ.erase (0 : H), u i) / a^2)
    (τ : F →+* k) (j : Fin 4) (α S : F)
    (ea : algebraMap k K (τ α) = a)
    (es : algebraMap k K (τ S) = ∑ i ∈ Finset.univ.erase (0 : H), u i)
    (f : Basis (Fin 2) k T) (d : Basis (Fin 2) k E) (qmap : T →ₗ[k] E)
    (cl : K →ₗ[k] E) (kill : ∀ z, cl (D z) = 0)
    (h₀ : cl 1 = d 0) (h₁ : cl (-x) = d 1)
    {C : Type u} [Category.{v} C] (dr : Cᵒᵖ ⥤ ModuleCat.{0} k)
    {X Y : C} (arrow : X ⟶ Y)
    (sa : dr.obj (Opposite.op X) ≃ₗ[k] E) (ta : dr.obj (Opposite.op Y) ≃ₗ[k] T)
    (A₀ : Matrix (Fin 2) (Fin 2) F)
    (form : A₀ = firstVeluMatrixLift j α S (Fintype.card H : F))
    (pull : qmap = sa.toLinearMap.comp ((dr.map arrow.op).hom.comp ta.symm.toLinearMap))
    (columns : let g := sa.toLinearMap.comp ((dr.map arrow.op).hom.comp ta.symm.toLinearMap);
               g (f 0) = cl a ∧ g (f 1) = cl (-target * a)) :
    (LinearMap.toMatrix f d qmap).transpose =
      ((firstQuotientScale j : F) • A₀).map τ := by
  rw [form, pull]
  exact firstVeluClassJoint D A B x y a target u v translated ha da hx dx dy hu sep du dv
    origin add trace τ j α S ea es f d _ cl kill h₀ h₁ columns.1 columns.2

#print axioms specialN7JointMatrix23
end Q484.Crystal.NeroFirstCopy