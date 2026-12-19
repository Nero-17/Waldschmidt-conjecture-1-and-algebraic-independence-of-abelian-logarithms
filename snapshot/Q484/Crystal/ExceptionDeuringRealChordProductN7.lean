import Q484.Crystal.ExceptionDeuringRealChordEvalN7

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 3000000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  {B : Type} [CommRing B] [Algebra L B]

noncomputable def firstDeuringChordSpecN7 (a : V.CoordinateRing →ₐ[L] B) :
    Over.mk (Spec.algebraMap L B) ⟶ Over.mk (Spec.algebraMap L V.CoordinateRing) :=
  Over.homMk (Spec.map (CommRingCat.ofHom a.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L V.CoordinateRing)) =
      Spec.map (CommRingCat.ofHom (algebraMap L B))
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact a.commutes c)

theorem firstDeuringChordSpecCompN7 (f : B →ₐ[L] L) (a : V.CoordinateRing →ₐ[L] B) :
    exceptionNeroSpecPoints L B f ≫ firstDeuringChordSpecN7 V a =
      exceptionNeroSpecPoints L V.CoordinateRing (f.comp a) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
    Spec.map (CommRingCat.ofHom a.toRingHom) =
    Spec.map (CommRingCat.ofHom (f.comp a).toRingHom)
  rw [← Spec.map_comp]
  rfl

theorem firstDeuringRealChordProductN7
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A)
    (l r m : V.CoordinateRing →ₐ[L] B)
    (factor : firstDeuringChordSpecN7 V m ≫ j =
      (firstDeuringChordSpecN7 V l ≫ j) * (firstDeuringChordSpecN7 V r ≫ j))
    (liftPair : ∀ (a b : V.CoordinateRing →ₐ[L] L),
      a (traceRingCoords V false) ≠ b (traceRingCoords V false) →
      ∃ f : B →ₐ[L] L, f.comp l = a ∧ f.comp r = b)
    (read : ∀ (f : B →ₐ[L] L) {x y u v : L},
      (f.comp l) (traceRingCoords V false) = x → (f.comp l) (traceRingCoords V true) = y →
      (f.comp r) (traceRingCoords V false) = u → (f.comp r) (traceRingCoords V true) = v →
      x ≠ u → (f.comp m) (traceRingCoords V false) = V.addX x u ((y - v) / (x - u)) ∧
        (f.comp m) (traceRingCoords V true) = V.addY x u y ((y - v) / (x - u)))
    {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v) (hx : x ≠ u) :
    ∃ t : V.CoordinateRing →ₐ[L] L,
      (exceptionNeroSpecPoints L V.CoordinateRing t ≫ j) =
        (exceptionNeroSpecPoints L V.CoordinateRing
          (traceAffinePoints V ⟨Point.some x y p,Point.some_ne_zero p⟩) ≫ j) *
        (exceptionNeroSpecPoints L V.CoordinateRing
          (traceAffinePoints V ⟨Point.some u v q,Point.some_ne_zero q⟩) ≫ j) ∧
      t (traceRingCoords V false) = V.addX x u ((y - v) / (x - u)) ∧
      t (traceRingCoords V true) = V.addY x u y ((y - v) / (x - u)) := by
  let P : {z : V.Point // z ≠ 0} := ⟨Point.some x y p,Point.some_ne_zero p⟩
  let Q : {z : V.Point // z ≠ 0} := ⟨Point.some u v q,Point.some_ne_zero q⟩
  have px : traceAffinePoints V P (traceRingCoords V false) = x :=
    congrFun (traceAffinePoints_coords V P) false
  have qu : traceAffinePoints V Q (traceRingCoords V false) = u :=
    congrFun (traceAffinePoints_coords V Q) false
  obtain ⟨f,fl,fr⟩ := liftPair (traceAffinePoints V P) (traceAffinePoints V Q)
    (by rw [px,qu]; exact hx)
  refine ⟨f.comp m, ?_, read f ?_ ?_ ?_ ?_ hx⟩
  · have h := congrArg (fun g => exceptionNeroSpecPoints L B f ≫ g) factor
    simp only [comp_mul, ← Category.assoc, firstDeuringChordSpecCompN7, fl, fr] at h
    exact h
  · rw [fl]; exact px
  · rw [fl]; exact congrFun (traceAffinePoints_coords V P) true
  · rw [fr]; exact qu
  · rw [fr]; exact congrFun (traceAffinePoints_coords V Q) true

#print axioms firstDeuringRealChordProductN7
end Q484.Crystal.NeroFirstCopy
