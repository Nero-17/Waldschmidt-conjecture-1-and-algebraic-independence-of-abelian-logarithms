import Q484.HeightFull.SigmaPoint

namespace Q484.Height.SigmaPeriods
open Q484.HeightGrid WeierstrassCurve.Affine
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K)
    {S A X Y ζ : ℂ → ℂ}
    (d : SlopeDisc S A X Y ζ ⊤)
    (u : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (aff : ∀ t, S t ≠ 0 → ∃ he, u t = Point.some (X t) (Y t/2) he)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0)

def gridAffineX : Point (W.baseChange L) → L
  | .zero => 0
  | .some x _ _ => x

def gridAffineY : Point (W.baseChange L) → L
  | .zero => 0
  | .some _ y _ => 2*y

include aff zeroes in
theorem gridAffineXY (Q : Point (W.baseChange L)) (z : ℂ)
    (eq : u z = complexPointEmbedding W L Q) (hQ : Q ≠ 0) :
    S z ≠ 0 ∧ algebraMap L ℂ (gridAffineX W Q) = X z ∧
      algebraMap L ℂ (gridAffineY W Q) = Y z := by
  have hz : S z ≠ 0 := by
    rw [Ne,zeroes,eq,map_eq_zero_iff _ (complexPointEmbedding_injective W L)]
    exact hQ
  refine ⟨hz,?_⟩
  cases Q with
  | zero => exact False.elim (hQ rfl)
  | some x y he => exact affine_xy W u aff x y he z hz eq

include d aff zeroes in
theorem gridAffineValue (Q : Point (W.baseChange L)) (z : ℂ)
    (eq : u z = complexPointEmbedding W L Q) (hQ : Q ≠ 0) :
    S z ≠ 0 ∧ (∃ x y : L, algebraMap L ℂ x = X z ∧ algebraMap L ℂ y = Y z) ∧
    ∀ (P : Point (W.baseChange L)) (q : ℂ), u q = complexPointEmbedding W L P →
      P ≠ 0 → Q ≠ P → Q ≠ -P → S (z+q) ≠ 0 ∧ X z-X q ≠ 0 := by
  obtain ⟨hz,hx,hy⟩ := gridAffineXY W u aff zeroes Q z eq hQ
  refine ⟨hz,⟨gridAffineX W Q,gridAffineY W Q,hx,hy⟩,?_⟩
  intro P q ep hP hne hneg
  have hq := (gridAffineXY W u aff zeroes P q ep hP).1
  have hp : S (z+q) ≠ 0 := by
    rw [Ne,zeroes,map_add,eq,ep,← map_add,map_eq_zero_iff _ (complexPointEmbedding_injective W L)]
    exact fun h => hneg (eq_neg_of_add_eq_zero_left h)
  have hm : S (z-q) ≠ 0 := by
    rw [Ne,zeroes,map_sub,eq,ep,← map_sub,map_eq_zero_iff _ (complexPointEmbedding_injective W L)]
    exact fun h => hne (sub_eq_zero.mp h)
  refine ⟨hp,?_⟩
  have e := d.diff z trivial q trivial
  rw [d.coord z trivial hz,d.coord q trivial hq] at e
  have hh : S (z+q) * S (z-q) = (X q-X z)*(S z^2*S q^2) := by
    linear_combination e
  intro h
  rw [sub_eq_zero.mp h,sub_self,zero_mul] at hh
  exact mul_ne_zero hp hm hh

#print axioms gridAffineValue
end
end Q484.Height.SigmaPeriods
