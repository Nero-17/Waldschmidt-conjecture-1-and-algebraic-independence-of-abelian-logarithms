import JVTreePullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q484.Curve

universe v
variable {X Y S T : Scheme.{v}}

theorem treeFiber_over_base (f : X ⟶ Y) (o : S ⟶ Y) (u : T ⟶ S)
    (x : X ⟶ S) (y : Y ⟶ S) (hf : f ≫ y = x) (ho : o ≫ y = 𝟙 S)
    (p : T ⟶ X) (hp : p ≫ f = u ≫ o) : p ≫ x = u := by
  rw [← hf, ← Category.assoc, hp, Category.assoc, ho, Category.comp_id]

def treeFiberForgetBase (f : X ⟶ Y) (o : S ⟶ Y) (u : T ⟶ S)
    (x : X ⟶ S) (y : Y ⟶ S) (hf : f ≫ y = x) (ho : o ≫ y = 𝟙 S) :
    {p : T ⟶ X // p ≫ x = u ∧ p ≫ f = u ≫ o} ≃
      {p : T ⟶ X // p ≫ f = u ≫ o} where
  toFun p := ⟨p.val, p.property.2⟩
  invFun p := ⟨p.val, treeFiber_over_base f o u x y hf ho p.val p.property, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def treePullbackSections (f : X ⟶ Y) (o : S ⟶ Y) (u : T ⟶ S)
    (x : X ⟶ S) (y : Y ⟶ S) (hf : f ≫ y = x) (ho : o ≫ y = 𝟙 S) :
    {p : T ⟶ X // p ≫ x = u ∧ p ≫ f = u ≫ o} ≃
      {w : T ⟶ pullback f o // w ≫ pullback.snd f o = u} :=
  (treeFiberForgetBase f o u x y hf ho).trans (treePullbackFiber f o u)

end Q484.Curve
