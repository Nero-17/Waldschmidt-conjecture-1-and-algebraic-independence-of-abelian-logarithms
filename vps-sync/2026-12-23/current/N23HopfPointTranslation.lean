import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Field.Defs

open WithConv
noncomputable section
namespace Q484.N23

variable {k B : Type*} [Field k] [CommRing B] [HopfAlgebra k B]

/-- Pullback of right translation by a character, using the given comultiplication. -/
def hopfRightTranslate (u : WithConv (B →ₐ[k] k)) : B →ₐ[k] B :=
  (toConv (AlgHom.id k B) * toConv ((Algebra.ofId k B).comp u.ofConv)).ofConv

theorem hopfRightTranslate_formula (u : WithConv (B →ₐ[k] k)) :
    hopfRightTranslate u =
      (Algebra.TensorProduct.lmul' k).comp
        ((Algebra.TensorProduct.map (AlgHom.id k B) ((Algebra.ofId k B).comp u.ofConv)).comp
          (Bialgebra.comulAlgHom k B)) := rfl

private theorem eval_translate {A : Type*} [CommRing A] [Algebra k A]
    (h : B →ₐ[k] A) (u : WithConv (B →ₐ[k] k)) :
    h.comp (hopfRightTranslate u) =
      (toConv h * toConv ((Algebra.ofId k A).comp u.ofConv)).ofConv := by
  have scalar : h.comp ((Algebra.ofId k B).comp u.ofConv) =
      (Algebra.ofId k A).comp u.ofConv := by
    apply AlgHom.ext
    intro b
    exact h.commutes (u.ofConv b)
  unfold hopfRightTranslate
  simp only [AlgHom.comp_convMul_distrib,ofConv_toConv,AlgHom.comp_id,scalar]

theorem hopfRightTranslate_comp (u v : WithConv (B →ₐ[k] k)) :
    (hopfRightTranslate u).comp (hopfRightTranslate v) = hopfRightTranslate (u * v) := by
  rw [eval_translate]
  unfold hopfRightTranslate
  rw [toConv_ofConv,mul_assoc,AlgHom.comp_convMul_distrib,toConv_ofConv]

theorem hopfRightTranslate_one :
    hopfRightTranslate (1 : WithConv (B →ₐ[k] k)) = AlgHom.id k B := by
  have scalar : toConv ((Algebra.ofId k B).comp
      (1 : WithConv (B →ₐ[k] k)).ofConv) = (1 : WithConv (B →ₐ[k] B)) := by
    apply WithConv.ext
    apply AlgHom.ext
    intro b
    rfl
  unfold hopfRightTranslate
  rw [scalar,mul_one,ofConv_toConv]

theorem hopfPointTranslation (P Q : B →ₐ[k] k) :
    ∃ σ : B ≃ₐ[k] B, Q.comp σ.toAlgHom = P ∧
      σ.toAlgHom = hopfRightTranslate ((toConv Q)⁻¹ * toConv P) ∧
      σ.symm.toAlgHom = hopfRightTranslate (((toConv Q)⁻¹ * toConv P)⁻¹) := by
  let u := (toConv Q)⁻¹ * toConv P
  have h₁ : (hopfRightTranslate u).comp (hopfRightTranslate (u⁻¹)) = AlgHom.id k B := by
    rw [hopfRightTranslate_comp,mul_inv_cancel,hopfRightTranslate_one]
  have h₂ : (hopfRightTranslate (u⁻¹)).comp (hopfRightTranslate u) = AlgHom.id k B := by
    rw [hopfRightTranslate_comp,inv_mul_cancel,hopfRightTranslate_one]
  refine ⟨AlgEquiv.ofAlgHom _ _ h₁ h₂,?_,rfl,rfl⟩
  change Q.comp (hopfRightTranslate u) = P
  rw [eval_translate]
  have scalar : (Algebra.ofId k k).comp u.ofConv = u.ofConv := by
    apply AlgHom.ext
    intro b
    rfl
  rw [scalar,toConv_ofConv]
  unfold u
  rw [← mul_assoc,mul_inv_cancel,one_mul,ofConv_toConv]

#print axioms hopfPointTranslation
end Q484.N23
