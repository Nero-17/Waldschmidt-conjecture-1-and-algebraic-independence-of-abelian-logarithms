import Q484.HeightFull.ActionArchAxes

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalCategory CategoryTheory.SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] {X Y : Over (Spec (.of K))}
  [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]

theorem actualBostJinUnique (op : X ⊗ X ⟶ X)
    (left : ∀ (T : Over (Spec (.of K))) (x : T ⟶ X), lift x (1 : T ⟶ X) ≫ op = x)
    (right : ∀ (T : Over (Spec (.of K))) (x : T ⟶ X), lift (1 : T ⟶ X) x ≫ op = x)
    (rigid : ActionSquareRigidity X) :
    op = CartesianMonoidalCategory.fst X X * CartesianMonoidalCategory.snd X X := by
  have h := actionArchAxes op left right rigid (X ⊗ X)
    (CartesianMonoidalCategory.fst X X) (CartesianMonoidalCategory.snd X X)
  have e : lift (CartesianMonoidalCategory.fst X X) (CartesianMonoidalCategory.snd X X) =
      𝟙 (X ⊗ X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.id_comp]
    · rw [lift_snd, Category.id_comp]
  rwa [e, Category.id_comp] at h

theorem actualBostJinIsoMul (i : X ≅ Y)
    (origin : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ X) ≫ i.hom = 1)
    (rigid : ActionSquareRigidity X) (T : Over (Spec (.of K))) (x y : T ⟶ X) :
    (x * y) ≫ i.hom = (x ≫ i.hom) * (y ≫ i.hom) := by
  have unit (S : Over (Spec (.of K))) : (1 : S ⟶ X) ≫ i.hom = 1 := by
    have h := congrArg (fun f : Over.mk (𝟙 (Spec (.of K))) ⟶ Y => toUnit S ≫ f) origin
    simpa only [← Category.assoc, MonObj.comp_one] using h
  let op : X ⊗ X ⟶ X := ((CartesianMonoidalCategory.fst X X ≫ i.hom) *
    (CartesianMonoidalCategory.snd X X ≫ i.hom)) ≫ i.inv
  have eval (S : Over (Spec (.of K))) (a b : S ⟶ X) :
      lift a b ≫ op = ((a ≫ i.hom) * (b ≫ i.hom)) ≫ i.inv := by
    unfold op
    rw [← Category.assoc, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      lift_fst, lift_snd]
  have h := actionArchAxes op (fun S a => by rw [eval, unit, mul_one, Category.assoc, i.hom_inv_id, Category.comp_id] )
    (fun S a => by rw [eval, unit, one_mul, Category.assoc, i.hom_inv_id, Category.comp_id] ) rigid T x y
  rw [eval] at h
  rw [← h, Category.assoc, i.inv_hom_id, Category.comp_id]

theorem actualBostJinIsoAxes (i : X ≅ Y)
    (origin : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ X) ≫ i.hom = 1)
    (axes : ∀ op : X ⊗ X ⟶ X,
      (∀ (T : Over (Spec (.of K))) (x : T ⟶ X), lift x (1 : T ⟶ X) ≫ op = 1) →
      (∀ (T : Over (Spec (.of K))) (x : T ⟶ X), lift (1 : T ⟶ X) x ≫ op = 1) → op = 1)
    (T : Over (Spec (.of K))) (x y : T ⟶ X) :
    (x * y) ≫ i.hom = (x ≫ i.hom) * (y ≫ i.hom) := by
  have unit (S : Over (Spec (.of K))) : (1 : S ⟶ X) ≫ i.hom = 1 := by
    have h := congrArg (fun f : Over.mk (𝟙 (Spec (.of K))) ⟶ Y => toUnit S ≫ f) origin
    simpa only [← Category.assoc, MonObj.comp_one] using h
  let op : X ⊗ X ⟶ X := ((CartesianMonoidalCategory.fst X X ≫ i.hom) *
    (CartesianMonoidalCategory.snd X X ≫ i.hom)) ≫ i.inv
  let m := CartesianMonoidalCategory.fst X X * CartesianMonoidalCategory.snd X X
  have eval (S : Over (Spec (.of K))) (a b : S ⟶ X) :
      lift a b ≫ op = ((a ≫ i.hom) * (b ≫ i.hom)) ≫ i.inv := by
    unfold op
    rw [← Category.assoc, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      lift_fst, lift_snd]
  have prod (S : Over (Spec (.of K))) (a b : S ⟶ X) : lift a b ≫ m = a * b := by
    unfold m
    rw [MonObj.comp_mul, lift_fst, lift_snd]
  have delta (S : Over (Spec (.of K))) (a b : S ⟶ X)
      (h : lift a b ≫ op = a * b) : lift a b ≫ (op / m) = 1 := by
    refine mul_right_cancel (show (lift a b ≫ (op / m)) * (lift a b ≫ m) = 1 * (lift a b ≫ m) from ?_)
    rw [← MonObj.comp_mul, div_mul_cancel, one_mul, prod, h]
  have eq : op = m := div_eq_one.mp (axes (op / m)
    (fun S a => delta S a 1 (by rw [eval, unit, mul_one, mul_one, Category.assoc, i.hom_inv_id, Category.comp_id]))
    (fun S a => delta S 1 a (by rw [eval, unit, one_mul, one_mul, Category.assoc, i.hom_inv_id, Category.comp_id])))
  have h := eval T x y
  rw [eq, prod] at h
  rw [h, Category.assoc, i.inv_hom_id, Category.comp_id]

#print axioms actualBostJinIsoAxes
#print axioms actualBostJinUnique
#print axioms actualBostJinIsoMul
end Q484.HeightFull
