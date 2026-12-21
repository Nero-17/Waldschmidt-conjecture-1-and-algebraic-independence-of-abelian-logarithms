import Mathlib

namespace Q484.CrystalFull
open Polynomial

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B] [FiniteDimensional k B]

private theorem descend72NilCharpolyN7 (f : Module.End k B) (h : IsNilpotent f) :
    f.charpoly = X ^ Module.finrank k B := by
  classical
  let b := Module.finBasis k B
  have hm : IsNilpotent (LinearMap.toMatrix b b f) :=
    h.map (LinearMap.toMatrixAlgEquiv b)
  have hp := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
    (M := LinearMap.toMatrix b b f) hm
  rw [LinearMap.charpoly_toMatrix, Fintype.card_fin] at hp
  exact sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp hp)

/-- The full vector-space length counts the multiplicity of the residue character. -/
theorem descend72NormCharpolyN7 (φ : B →ₐ[k] k)
    (hn : ∀ z : B, φ z = 0 → IsNilpotent z) (x : B) :
    (Algebra.lmul k B x).charpoly = (X - C (φ x)) ^ Module.finrank k B := by
  have h := (hn (x - algebraMap k B (φ x)) (by simp)).map (Algebra.lmul k B)
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one] at h
  have he := LinearMap.charpoly_sub_smul
    (Algebra.lmul k B x - φ x • (1 : Module.End k B)) (-φ x)
  have shift : (Algebra.lmul k B x - φ x • (1 : Module.End k B)) -
      (-φ x) • (1 : Module.End k B) = Algebra.lmul k B x := by
    rw [_root_.neg_smul (φ x) (1 : Module.End k B), sub_neg_eq_add, sub_add_cancel]
  rw [shift, descend72NilCharpolyN7 _ h] at he
  simpa only [pow_comp, X_comp, map_neg, sub_eq_add_neg] using he

theorem descend72NormLengthN7 (φ : B →ₐ[k] k)
    (hn : ∀ z : B, φ z = 0 → IsNilpotent z) (x : B) :
    LinearMap.det (Algebra.lmul k B x) = φ x ^ Module.finrank k B := by
  have h := (hn (algebraMap k B (φ x) - x) (by simp)).map (Algebra.lmul k B)
  rw [map_sub, AlgHom.commutes] at h
  have he := LinearMap.eval_charpoly
    (algebraMap k (Module.End k B) (φ x) - Algebra.lmul k B x) (φ x)
  rw [sub_sub_cancel, descend72NilCharpolyN7 _ h, eval_pow, eval_X] at he
  exact he.symm

#print axioms descend72NormCharpolyN7
#print axioms descend72NormLengthN7
end Q484.CrystalFull
