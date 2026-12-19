import Q484.Crystal.ExceptionNeroSpecialN7RedDiagram23

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
universe u v
variable {M : Type u} [Category.{v} M]

theorem specialN7SectionComp23
    {R S T η : M} (f : S ⟶ T) (generic : η ⟶ R)
    (separated : Function.Injective (fun t : R ⟶ T => generic ≫ t))
    {A A' : Type} (q : A → A')
    (liftS : A → (R ⟶ S)) (liftT : A' → (R ⟶ T))
    (ptS : A → (η ⟶ S)) (ptT : A' → (η ⟶ T))
    (source : ∀ z, generic ≫ liftS z = ptS z)
    (target : ∀ w, generic ≫ liftT w = ptT w)
    (quotient : ∀ z, ptS z ≫ f = ptT (q z)) :
    ∀ z, liftS z ≫ f = liftT (q z) := by
  intro z
  apply separated
  change generic ≫ liftS z ≫ f = generic ≫ liftT (q z)
  rw [← Category.assoc, source, quotient, target]

#print axioms specialN7SectionComp23
end Q484.Crystal.NeroFirstCopy
