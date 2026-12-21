import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q484.Height.SegreChart
noncomputable section

variable {K : Type} [Field K] {X Y X' Y' : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ Spec (CommRingCat.of K))
    (f' : X' ⟶ Spec (CommRingCat.of K)) (g' : Y' ⟶ Spec (CommRingCat.of K))
    (i : X ≅ X') (j : Y ≅ Y') (hi : i.hom ≫ f' = f) (hj : j.hom ≫ g' = g)

def chartTransport (hi : i.hom ≫ f' = f) (hj : j.hom ≫ g' = g) :
    pullback f g ≅ pullback f' g' where
  hom := pullback.lift (pullback.fst f g ≫ i.hom) (pullback.snd f g ≫ j.hom)
    (by rw [Category.assoc, Category.assoc, hi, hj, pullback.condition])
  inv := pullback.lift (pullback.fst f' g' ≫ i.inv) (pullback.snd f' g' ≫ j.inv)
    (by
      have h₁ : i.inv ≫ f = f' := by rw [← hi, Iso.inv_hom_id_assoc]
      have h₂ : j.inv ≫ g = g' := by rw [← hj, Iso.inv_hom_id_assoc]
      rw [Category.assoc, Category.assoc, h₁, h₂, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem chartTransport_fst :
    (chartTransport f g f' g' i j hi hj).hom ≫ pullback.fst f' g' =
      pullback.fst f g ≫ i.hom := by simp [chartTransport]

@[reassoc (attr := simp)]
theorem chartTransport_snd :
    (chartTransport f g f' g' i j hi hj).hom ≫ pullback.snd f' g' =
      pullback.snd f g ≫ j.hom := by simp [chartTransport]

def chartExchange : pullback f g ≅ pullback g f where
  hom := pullback.lift (pullback.snd f g) (pullback.fst f g) pullback.condition.symm
  inv := pullback.lift (pullback.snd g f) (pullback.fst g f) pullback.condition.symm
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

theorem chartExchange_natural :
    (chartTransport f g f' g' i j hi hj).hom ≫ (chartExchange f' g').hom =
      (chartExchange f g).hom ≫ (chartTransport g f g' f' j i hj hi).hom := by
  apply pullback.hom_ext <;> simp [chartExchange]

#print axioms chartExchange_natural
end
end Q484.Height.SegreChart
