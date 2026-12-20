import Q484.Crystal.TraceSpecialQuotient

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal

/-- Specialize the quotient to the chosen target using only the two kernel
squares and the factorization property of isogenies (Conrad, 1.3).
The common kernel inclusion comes from base change in Proposition 1.5. -/
theorem exceptionSpecialModel {k : Type} [Field k] {X Y Z H : Scheme.{0}}
    (b : X ⟶ Spec (.of k)) (c : Y ⟶ Spec (.of k)) (d : Z ⟶ Spec (.of k))
    (O : Spec (.of k) ⟶ X) (P : Spec (.of k) ⟶ Y) (Q : Spec (.of k) ⟶ Z)
    (i : H ⟶ X) (q : X ⟶ Y) (φ : X ⟶ Z) [Epi q] [Epi φ]
    (qc : q ≫ c = b) (φd : φ ≫ d = b) (qo : O ≫ q = P) (φo : O ≫ φ = Q)
    (kq : IsPullback i (i ≫ b) q P) (kφ : IsPullback i (i ≫ b) φ Q)
    (uq : TraceKillsKernel b i φ Q → ∃ a : Y ⟶ Z, q ≫ a = φ)
    (uφ : TraceKillsKernel b i q P → ∃ a : Z ⟶ Y, φ ≫ a = q) :
    ∃! e : Y ≅ Z, q ≫ e.hom = φ ∧ e.hom ≫ d = c ∧ P ≫ e.hom = Q := by
  obtain ⟨e,he,hunique⟩ := trace_kernel_quotient_iso_epi b i i q φ P Q
    (Iso.refl H) (Category.id_comp i) kq.w kφ.w uq uφ
  exact ⟨e, ⟨he, trace_quotient_iso_base_zero e he (qc.trans φd.symm) O qo φo⟩,
    fun _ h => hunique _ h.1⟩

#print axioms exceptionSpecialModel
end Q484.Crystal
