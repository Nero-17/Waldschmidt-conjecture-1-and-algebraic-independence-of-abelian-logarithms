import Q484.Crystal.ExceptionSpecialModel

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal

/-- For split finite étale kernels the two inclusions need only agree on
the matching components. The two tests are the coproduct uniqueness
properties for maps to the opposite targets. -/
theorem exceptionCommonQuotient {k : Type} [Field k] {X Y Z H J : Scheme.{0}}
    (b : X ⟶ Spec (.of k)) (c : Y ⟶ Spec (.of k)) (d : Z ⟶ Spec (.of k))
    (O : Spec (.of k) ⟶ X) (P : Spec (.of k) ⟶ Y) (Q : Spec (.of k) ⟶ Z)
    (i : H ⟶ X) (j : J ⟶ X) (q : X ⟶ Y) (φ : X ⟶ Z) [Epi q] [Epi φ]
    (qc : q ≫ c = b) (φd : φ ≫ d = b) (qo : O ≫ q = P) (φo : O ≫ φ = Q)
    (kq : IsPullback i (i ≫ b) q P) (kφ : IsPullback j (j ≫ b) φ Q)
    {L T : Type} (f : L ≃ T) (s : L → (Spec (.of k) ⟶ H))
    (t : T → (Spec (.of k) ⟶ J)) (matching : ∀ x, s x ≫ i = t (f x) ≫ j)
    (testH : ∀ a a' : H ⟶ Z, (∀ x, s x ≫ a = s x ≫ a') → a = a')
    (testJ : ∀ a a' : J ⟶ Y, (∀ y, t y ≫ a = t y ≫ a') → a = a')
    (uq : TraceKillsKernel b i φ Q → ∃ a : Y ⟶ Z, q ≫ a = φ)
    (uφ : TraceKillsKernel b j q P → ∃ a : Z ⟶ Y, φ ≫ a = q) :
    ∃! e : Y ≅ Z, q ≫ e.hom = φ ∧ e.hom ≫ d = c ∧ P ≫ e.hom = Q := by
  have hφ : TraceKillsKernel b i φ Q := by
    apply testH
    intro x
    simpa only [← Category.assoc, matching] using
      congrArg (fun a => t (f x) ≫ a) kφ.w
  have hq : TraceKillsKernel b j q P := by
    apply testJ
    intro y
    obtain ⟨x,rfl⟩ := f.surjective y
    simpa only [← Category.assoc, matching] using
      congrArg (fun a => s x ≫ a) kq.w
  obtain ⟨e,he,unique⟩ := trace_kernel_quotient_iso_epi b i i q φ P Q
    (Iso.refl H) (Category.id_comp i) kq.w hφ uq (fun _ => uφ hq)
  exact ⟨e, ⟨he, trace_quotient_iso_base_zero e he (qc.trans φd.symm) O qo φo⟩,
    fun _ h => unique _ h.1⟩

#print axioms exceptionCommonQuotient
end Q484.Crystal
