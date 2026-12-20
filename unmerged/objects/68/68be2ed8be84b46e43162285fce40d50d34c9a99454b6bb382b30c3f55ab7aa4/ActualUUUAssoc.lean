import Q484.HeightFull.ActualUUUSeparate
import Q484.HeightFull.ActualPolarAssoc
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace MonoidalCategory
open Q484.Geometry ActualVectorAtlas Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {X : Over (Spec (.of K))}
variable {U : A.variety.left.Opens} {i : 𝔸(Unit; U.toScheme) ⟶ X.left}
  {uniform : ℂ → A.pointsOver ℂ} {m : X ⊗ X ⟶ X}
  {S D P Y ζ : ℂ → ℂ} (disc : SlopeDisc S D P Y ζ ⊤)
  (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
  (sumRule : ∀ {x y : (Over.mk (fieldSpecMap K ℂ)) ⟶ X} {u v a b : ℂ},
    readU (A:=A) (X:=X) U i uniform x u a → readU (A:=A) (X:=X) U i uniform y v b →
    S u ≠ 0 → S v ≠ 0 → S (u+v) ≠ 0 → P u ≠ P v →
    readU (A:=A) (X:=X) U i uniform (plus m x y) (u+v) (a+b-coverSlope P Y u v))

include disc simple sumRule in
theorem actualUUUComm {x y : (Over.mk (fieldSpecMap K ℂ)) ⟶ X} {u v a b : ℂ}
    (hx : readU (A:=A) (X:=X) U i uniform x u a) (hy : readU (A:=A) (X:=X) U i uniform y v b)
    (hu : S u ≠ 0) (hv : S v ≠ 0) (huv : S (u+v) ≠ 0) (ne : P u ≠ P v) :
    plus m x y = plus m y x := by
  have h : readU (A:=A) (X:=X) U i uniform (plus m x y) (u+v) (a+b-coverSlope P Y u v) := @sumRule x y u v a b hx hy hu hv huv ne
  rw [actualPolarComm disc simple u v a b hu hv huv, add_comm u v] at h
  exact actualUUUSeparate h (sumRule hy hx hv hu (by rwa [add_comm v u]) ne.symm)

include disc simple sumRule in
theorem actualUUUAssoc {x y z : (Over.mk (fieldSpecMap K ℂ)) ⟶ X} {u v w a b c : ℂ}
    (hx : readU (A:=A) (X:=X) U i uniform x u a) (hy : readU (A:=A) (X:=X) U i uniform y v b)
    (hz : readU (A:=A) (X:=X) U i uniform z w c)
    (hu : S u ≠ 0) (hv : S v ≠ 0) (hw : S w ≠ 0)
    (huv : S (u+v) ≠ 0) (hvw : S (v+w) ≠ 0) (ht : S (u+v+w) ≠ 0)
    (n₁ : P u ≠ P v) (n₂ : P v ≠ P w)
    (n₃ : P (u+v) ≠ P w) (n₄ : P u ≠ P (v+w)) :
    plus m (plus m x y) z = plus m x (plus m y z) := by
  have left : readU (A:=A) (X:=X) U i uniform (plus m (plus m x y) z) (u+v+w) ((a+b-coverSlope P Y u v)+c-coverSlope P Y (u+v) w) := sumRule (sumRule hx hy hu hv huv n₁) hz huv hw ht n₃
  have right : readU (A:=A) (X:=X) U i uniform (plus m x (plus m y z)) (u+(v+w)) (a+(b+c-coverSlope P Y v w)-coverSlope P Y u (v+w)) := sumRule hx (sumRule hy hz hv hw hvw n₂) hu hvw
    (by rwa [← add_assoc u v w]) n₄
  rw [actualPolarAssoc disc simple u v w a b c hu hv hw huv hvw ht, add_assoc u v w] at left
  exact actualUUUSeparate left right

#print axioms actualUUUComm
#print axioms actualUUUAssoc
end Q484.HeightFull
