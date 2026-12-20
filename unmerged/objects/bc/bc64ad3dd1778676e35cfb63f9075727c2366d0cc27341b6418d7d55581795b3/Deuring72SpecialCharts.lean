import Q484.Crystal.TraceSpecialQuotient

open CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
open Q484.Crystal
universe u

theorem deuring72_special_charts {k : Type u} [Field k] {X Y U V K A : Scheme.{u}}
    (b : X ⟶ Spec (.of k)) (c : Y ⟶ Spec (.of k))
    (O : Spec (.of k) ⟶ X) (O' : Spec (.of k) ⟶ Y)
    (π : X ⟶ U) [Mono π] (π' : Y ⟶ V) (m : U ⟶ V)
    (f : X ⟶ Y) [Epi f] (β : X ⟶ X) [Epi β]
    (square : π ≫ m = f ≫ π') (fb : f ≫ c = b) (βb : β ≫ b = b)
    (fo : O ≫ f = O') (βo : O ≫ β = O)
    (i : K ⟶ X) (j : A ⟶ X)
    (matchKernel : ∃ e : K ≅ A, e.hom ≫ j ≫ π = i ≫ π)
    (k₁ : IsPullback i (i ≫ b) f O') (k₂ : IsPullback j (j ≫ b) β O)
    (uf : TraceKillsKernel b i β O → ∃ a : Y ⟶ X, f ≫ a = β)
    (ug : TraceKillsKernel b j f O' → ∃ a : X ⟶ Y, β ≫ a = f) 
    {P : Type*} (act : P → P) (pt : P → (Spec (.of k) ⟶ X))
    (hpt : ∀ x, pt x ≫ β = pt (act x))
    (src : P → (Spec (.of k) ⟶ U)) (hsrc : ∀ x, src x = pt x ≫ π) :
    ∃ e : Y ≅ X, f ≫ e.hom = β ∧ e.hom ≫ b = c ∧ O' ≫ e.hom = O ∧
      ∀ (dst : P → (Spec (.of k) ⟶ V)), (∀ x, dst x = pt x ≫ e.inv ≫ π') →
        ∀ x, src x ≫ m = dst (act x) := by
  obtain ⟨e,he,base,unit,sq⟩ := trace_special_quotient b c O O' π π' m f β square fb βb
    fo βo i j matchKernel k₁ k₂ uf ug
  refine ⟨e,he,base,unit,?_⟩
  intro dst hd x
  rw [hsrc, Category.assoc, sq, ← Category.assoc, hpt, hd]

#print axioms deuring72_special_charts
end Q484.CrystalFull
