import Q484.Katz.Isogeny
import Q484.Crystal.ExceptionQuotient

namespace Q484.Crystal
open CategoryTheory

variable {C : Type*} [Category.{0} C] [Preadditive C] [CategoryTheory.Linear ℚ C]

/-- In the rational isogeny category the actual quotient followed by the
special-fibre identification transports the whole endomorphism algebra. -/
theorem exceptionEndTransport {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ X)
    (d : ℚ) (hd : d ≠ 0) (fg : f ≫ g = d • 𝟙 X) (gf : g ≫ f = d • 𝟙 Y)
    (e : Y ≅ Z) :
    ∃ σ : End X ≃ₐ[ℚ] End Z, ∀ a : End X,
      a.asHom ≫ (f ≫ e.hom) = (f ≫ e.hom) ≫ (σ a).asHom := by
  let u := Q484.Katz.rationalIso f g d hd fg gf ≪≫ e
  refine ⟨endIso u, ?_⟩
  intro a
  change a.asHom ≫ u.hom = u.hom ≫ (u.inv ≫ a.asHom ≫ u.hom)
  rw [← Category.assoc u.hom u.inv, u.hom_inv_id, Category.id_comp]

/-- Uniform labels may be chosen independently on the two sides. The
matrix naturality input only needs to be given on commuting squares. -/
theorem exceptionEndTransportField (k : Type) {K α ι κ : Type}
    [Field k] [Field K] [Algebra k K]
    (X Y Z : α → C) (f : ∀ x, X x ⟶ Y x) (g : ∀ x, Y x ⟶ X x)
    (d : α → ℚ) (hd : ∀ x, d x ≠ 0)
    (fg : ∀ x, f x ≫ g x = d x • 𝟙 (X x))
    (gf : ∀ x, g x ≫ f x = d x • 𝟙 (Y x))
    (e : ∀ x, Y x ≅ Z x)
    (a : ∀ x, ι ≃ End (X x)) (b : ∀ x, κ ≃ End (Z x))
    (M : α → ι → Matrix (Fin 2) (Fin 2) K)
    (N : α → κ → Matrix (Fin 2) (Fin 2) K)
    (s : Finset α) (A : α → (Matrix (Fin 2) (Fin 2) k)ˣ)
    (nat : ∀ x ∈ s, ∀ i j,
      (a x i).asHom ≫ (f x ≫ (e x).hom) = (f x ≫ (e x).hom) ≫ (b x j).asHom →
      (algebraMap k K).mapMatrix (A x).val * M x i =
        N x j * (algebraMap k K).mapMatrix (A x).val) :
    periodField k (endoEntries M) s = periodField k (endoEntries N) s := by
  choose σ hσ using fun x => exceptionEndTransport (f x) (g x) (d x) (hd x) (fg x) (gf x) (e x)
  apply exceptionQuotient k M N s
    (fun x => ((a x).trans (σ x).toEquiv).trans (b x).symm) A
  intro x hx i
  apply nat x hx
  change (a x i).asHom ≫ (f x ≫ (e x).hom) =
    (f x ≫ (e x).hom) ≫ (b x ((b x).symm (σ x (a x i)))).asHom
  rw [(b x).apply_symm_apply]
  exact hσ x (a x i)

#print axioms exceptionEndTransport
#print axioms exceptionEndTransportField
end Q484.Crystal
