import Q484.Crystal.ExceptionNeroSpecialN7Functor

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
universe u v w

theorem specialN7ReadAnti {C : Type u} [Category.{v} C]
    {K H : Type} [Field K] [AddCommGroup H] [Module K H]
    {S : Type w} [Ring S] (F : Cᵒᵖ ⥤ ModuleCat.{0} K)
    {A : C} (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (g : S → (A ⟶ A)) (h1 : g 1 = 𝟙 A)
    (hmul : ∀ s t, g (s * t) = g t ≫ g s)
    (a : S →+ Module.End K H) (ha : ∀ s, specialN7Read F x x (g s) = a s) :
    a 1 = 1 ∧ ∀ s t, a (s * t) = a t * a s := by
  constructor
  · rw [← ha, h1]
    exact LinearMap.ext (specialN7ReadId F x)
  · intro s t
    rw [← ha (s * t), hmul, ← ha t, ← ha s]
    exact LinearMap.ext (specialN7ReadComp F x x x (g t) (g s))

#print axioms specialN7ReadAnti
end Q484.Crystal.NeroFirstCopy
