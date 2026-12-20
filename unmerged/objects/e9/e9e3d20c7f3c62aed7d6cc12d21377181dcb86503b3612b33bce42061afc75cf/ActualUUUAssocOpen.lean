import Q484.HeightFull.ActualUUUAssoc
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace MonoidalCategory
open Q484.Geometry ActualVectorAtlas Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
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

include disc in
theorem actualUUUXne {u v : ℂ} (hu : S u ≠ 0) (hv : S v ≠ 0)
    (hs : S (u+v) ≠ 0) (hd : S (u-v) ≠ 0) : P u ≠ P v := by
  intro eq
  have h := disc.diff u trivial v trivial
  rw [disc.coord u trivial hu,disc.coord v trivial hv,eq] at h
  exact mul_ne_zero hs hd (h.trans (by ring))

variable (π : X ⟶ A.variety)
  (lift : ∀ x : (Over.mk (fieldSpecMap K ℂ)) ⟶ X, (x ≫ π).left (⊥ : PrimeSpectrum ℂ) ∈ U →
    ∃ u a : ℂ, x ≫ π = (uniform u).toMul ∧ readU (A:=A) (X:=X) U i uniform x u a)
  (add : ∀ u v, (uniform (u+v)).toMul = (uniform u).toMul * (uniform v).toMul)
  (sub : ∀ u v, (uniform (u-v)).toMul = (uniform u).toMul / (uniform v).toMul)
  (nz : ∀ u, (uniform u).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U → S u ≠ 0)
local notation "ok" => (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ A.variety => p.left (⊥ : PrimeSpectrum ℂ) ∈ U)

include disc simple sumRule lift add sub nz in
theorem actualUUUCommOpen (x y : (Over.mk (fieldSpecMap K ℂ)) ⟶ X)
    (hx : ok (x ≫ π)) (hy : ok (y ≫ π))
    (hp : ok ((x ≫ π) * (y ≫ π))) (hq : ok ((x ≫ π) / (y ≫ π))) :
    plus m x y = plus m y x := by
  obtain ⟨u,a,eu,rx⟩ := lift x hx
  obtain ⟨v,b,ev,ry⟩ := lift y hy
  rw [eu] at hx
  rw [ev] at hy
  rw [eu,ev,← add] at hp
  rw [eu,ev,← sub] at hq
  exact actualUUUComm disc simple sumRule rx ry (nz u hx) (nz v hy) (nz _ hp)
    (actualUUUXne disc (nz u hx) (nz v hy) (nz _ hp) (nz _ hq))

include disc simple sumRule lift add sub nz in
theorem actualUUUAssocOpen (x y z : (Over.mk (fieldSpecMap K ℂ)) ⟶ X)
    (hx : ok (x ≫ π)) (hy : ok (y ≫ π)) (hz : ok (z ≫ π))
    (hp : ok ((x ≫ π) * (y ≫ π))) (hq : ok ((y ≫ π) * (z ≫ π)))
    (ht : ok ((x ≫ π) * (y ≫ π) * (z ≫ π)))
    (h₁ : ok ((x ≫ π) / (y ≫ π))) (h₂ : ok ((y ≫ π) / (z ≫ π)))
    (h₃ : ok ((x ≫ π) * (y ≫ π) / (z ≫ π)))
    (h₄ : ok ((x ≫ π) / ((y ≫ π) * (z ≫ π)))) :
    plus m (plus m x y) z = plus m x (plus m y z) := by
  obtain ⟨u,a,eu,rx⟩ := lift x hx
  obtain ⟨v,b,ev,ry⟩ := lift y hy
  obtain ⟨w,c,ew,rz⟩ := lift z hz
  rw [eu] at hx
  rw [ev] at hy
  rw [ew] at hz
  rw [eu,ev,← add] at hp
  rw [ev,ew,← add] at hq
  rw [eu,ev,ew,← add,← add] at ht
  rw [eu,ev,← sub] at h₁
  rw [ev,ew,← sub] at h₂
  rw [eu,ev,ew,← add,← sub] at h₃ h₄
  exact actualUUUAssoc disc simple sumRule rx ry rz (nz u hx) (nz v hy) (nz w hz)
    (nz _ hp) (nz _ hq) (nz _ ht)
    (actualUUUXne disc (nz u hx) (nz v hy) (nz _ hp) (nz _ h₁))
    (actualUUUXne disc (nz v hy) (nz w hz) (nz _ hq) (nz _ h₂))
    (actualUUUXne disc (nz _ hp) (nz w hz) (nz _ ht) (nz _ h₃))
    (actualUUUXne disc (nz u hx) (nz _ hq) (by rw [← add_assoc]; exact nz _ ht) (nz _ h₄))

#print axioms actualUUUCommOpen
#print axioms actualUUUAssocOpen
end Q484.HeightFull
