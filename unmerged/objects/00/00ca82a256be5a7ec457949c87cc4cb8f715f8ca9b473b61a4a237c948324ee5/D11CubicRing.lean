import Mathlib
namespace Q484.TenBridge
open MvPolynomial
noncomputable section
def d11Relation : MvPolynomial (Fin 2) ℚ :=
  X 1 - X 0 ^ 3 + X 0 * X 1 ^ 2
def d11Ideal : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {d11Relation}
abbrev D11Ring := MvPolynomial (Fin 2) ℚ ⧸ d11Ideal
def d11Var (i : Fin 2) : D11Ring := Ideal.Quotient.mkₐ ℚ d11Ideal (X i)

theorem d11_ext {R : Type*} [CommRing R] [Algebra ℚ R]
    (f g : D11Ring →ₐ[ℚ] R)
    (ht : f (d11Var 0) = g (d11Var 0)) (hw : f (d11Var 1) = g (d11Var 1)) : f = g := by
  have h : f.comp (Ideal.Quotient.mkₐ ℚ d11Ideal) =
      g.comp (Ideal.Quotient.mkₐ ℚ d11Ideal) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact ht
    · exact hw
  apply AlgHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun h p

theorem d11_equation : d11Var 1 = d11Var 0 ^ 3 - d11Var 0 * d11Var 1 ^ 2 := by
  have h : Ideal.Quotient.mkₐ ℚ d11Ideal d11Relation = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  unfold d11Relation at h
  rw [map_add, map_sub, map_mul, map_pow, map_pow] at h
  unfold d11Var
  linear_combination h

theorem d11_lift (a b : ℚ)
    (h : (TrivSqZeroExt.inr b : DualNumber ℚ) =
      (TrivSqZeroExt.inr a : DualNumber ℚ) ^ 3 -
      (TrivSqZeroExt.inr a : DualNumber ℚ) * (TrivSqZeroExt.inr b : DualNumber ℚ) ^ 2) :
    ∃ φ : D11Ring →ₐ[ℚ] DualNumber ℚ,
      φ (d11Var 0) = TrivSqZeroExt.inr a ∧ φ (d11Var 1) = TrivSqZeroExt.inr b := by
  let f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] DualNumber ℚ :=
    aeval ![TrivSqZeroExt.inr a, TrivSqZeroExt.inr b]
  have hk : d11Ideal ≤ RingHom.ker f.toRingHom := by
    rw [d11Ideal, Ideal.span_le]
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    change f d11Relation = 0
    simp only [f,d11Relation,map_add,map_sub,map_mul,map_pow,aeval_X,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination h
  refine ⟨Ideal.Quotient.liftₐ d11Ideal f (fun p hp => hk hp), ?_, ?_⟩
  · change f (X 0) = _
    simp [f]
  · change f (X 1) = _
    simp [f]
#print axioms d11_lift
end
end Q484.TenBridge
