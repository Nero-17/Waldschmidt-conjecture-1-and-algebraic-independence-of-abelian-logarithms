import Q484.HeightFull.RankStopSectionMarks
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division Q484.HeightFull Q484.Crystal
open Q484.Height.SigmaPeriods WeierstrassCurve.Affine Q484.AddSection Q484.HeightGrid
open Q484.Height.ComplexFactor Q484.Upper Q484.Height.MarkedProjection
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option quotPrecheck false

variable {I K F L : Type} [LinearOrder I]
    [Field K] [NumberField K] [DecidableEq K] [Field F] [CharZero F] [DecidableEq F]
    [Algebra K F] [Field L] [CharZero L] [Algebra K L] [DecidableEq L]
    [Algebra F L] [IsScalarTower K F L]
    (D : WeierstrassCurve.Affine ℤ) (hD : D.Δ ≠ 0)
local notation "W" => markedShort (algebraMap ℚ K ((D.c₄ : ℚ)/12)) (algebraMap ℚ K ((D.c₆ : ℚ)/216))
local notation "G" => (D.map (Int.castRingHom ℚ)).Point

noncomputable def rankStopSectionY (P : I → G) (i : I) : ℚ :=
  2 * bernardiY (P i) + (D.a₁ : ℚ) * bernardiX (P i) + D.a₃

theorem rankStopSectionSingle {A : AbelianVariety K} (P : I → G) (free : LinearIndependent ℤ P)
    (m : ℕ) (hm : 0 < m)
    (marks : I → A.points) (label : ∀ i : I, upperMarks i → A.points)
    (ground : A.points →+ (W).Point) (inj : Function.Injective ground)
    (hmarks : ∀ i, ground (marks i) = rankFrameImage D hD K (m • P i))
    (labels : ∀ i j, ground (label i j) = rankFrameImage D hD K (m • P j.val))
    (b : A.pointsOver L ≃+ Point ((W).baseChange L))
    (compat : ∀ y, b (restrictPoints A.variety (fieldPointArrow K L) y) =
      abscissaPoint W (algebraMap K L) (ground y))
    (φ : A.pointsOver F → Point ((W).baseChange F))
    (cast : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ y) =
      b (towerPoints K F L A.variety y)) :
    let pts := fun i => m • P i
    let mark := fun i j => restrictPoints A.variety (fieldPointArrow K F) (label i j)
    (∀ i j, mark i j = restrictPoints A.variety (fieldPointArrow K F) (marks j.val)) ∧
    (∀ i j, markedX (φ (mark i j)) =
      algebraMap K F (algebraMap ℚ K ((rankStopSectionZ D pts j.val)⁻¹))) ∧
    (∀ i j, markedY (φ (mark i j)) =
      algebraMap K F (algebraMap ℚ K (rankStopSectionY D pts j.val))) ∧
    (∀ i j, gridAffineX W (φ (mark i j)) = (algebraMap ℚ F (rankStopSectionZ D pts j.val))⁻¹) ∧
    (∀ i j, gridAffineY W (φ (mark i j)) = algebraMap ℚ F (rankStopSectionY D pts j.val)) := by
  intro pts mark
  have hp (i : I) : pts i ≠ 0 := Q484.Signed.cm_point_free free i m hm
  obtain ⟨hmark,hx,hr⟩ := rankStopSectionMarks D hD pts hp marks label ground inj hmarks labels b compat φ cast
  have hy (i : I) (j : upperMarks i) : markedY (φ (mark i j)) =
      algebraMap K F (algebraMap ℚ K (rankStopSectionY D pts j.val)) := by
    have tower : towerArrow K F L ≫ fieldPointArrow K F = fieldPointArrow K L := by
      apply Over.OverMorphism.ext
      exact Over.w (towerArrow K F L)
    have baseEq : towerPoints K F L A.variety (mark i j) =
        restrictPoints A.variety (fieldPointArrow K L) (label i j) := by
      change Additive.ofMul (towerArrow K F L ≫ fieldPointArrow K F ≫ (label i j).toMul) =
        Additive.ofMul (fieldPointArrow K L ≫ (label i j).toMul)
      rw [← Category.assoc,tower]
    have mapY (Q : Point ((W).baseChange F)) :
        algebraMap F L (markedY Q) =
          markedY (Point.map (W' := W) (IsScalarTower.toAlgHom K F L) Q) := by
      cases Q with
      | zero => exact map_zero _
      | some x y h =>
        change algebraMap F L (2*y) = 2 * algebraMap F L y
        rw [map_mul,map_ofNat]
    have baseY (Q : (W).Point) : markedY (abscissaPoint W (algebraMap K L) Q) =
        algebraMap K L (markedY Q) := by
      cases Q with
      | zero => exact (map_zero _).symm
      | some x y h =>
        change 2 * algebraMap K L y = algebraMap K L (2*y)
        rw [map_mul,map_ofNat]
    apply (algebraMap F L).injective
    rw [mapY,cast,baseEq,compat,baseY,labels,rankFrameImage_Y D hD K _ (hp j.val),
      ← IsScalarTower.algebraMap_apply K F L]
    rfl
  refine ⟨hmark,hx,hy,?_,?_⟩
  · intro i j
    exact (inv_inv _).symm.trans (congrArg Inv.inv (hr i j))
  · intro i j
    have same (Q : Point ((W).baseChange F)) : gridAffineY W Q = markedY Q := by cases Q <;> rfl
    rw [same,hy]
    exact DFunLike.congr_fun (Subsingleton.elim ((algebraMap K F).comp (algebraMap ℚ K))
      (algebraMap ℚ F)) _
theorem rankStopSectionSingleActual {A : AbelianVariety K} (P : I → G) (free : LinearIndependent ℤ P)
    (m : ℕ) (hm : 0 < m)
    (label : ∀ i : I, upperMarks i → A.points)
    (ground : A.points →+ (W).Point) (inj : Function.Injective ground)
    (sur : Function.Surjective ground)
    (labels : ∀ i j, ground (label i j) = rankFrameImage D hD K (m • P j.val))
    (b : A.pointsOver L ≃+ Point ((W).baseChange L))
    (compat : ∀ y, b (restrictPoints A.variety (fieldPointArrow K L) y) =
      abscissaPoint W (algebraMap K L) (ground y))
    (φ : A.pointsOver F → Point ((W).baseChange F))
    (cast : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ y) =
      b (towerPoints K F L A.variety y)) :
    let pts := fun i => m • P i
    let marks := fun i => Function.surjInv sur (rankFrameImage D hD K (pts i))
    let mark := fun i j => restrictPoints A.variety (fieldPointArrow K F) (label i j)
    (∀ i j, mark i j = restrictPoints A.variety (fieldPointArrow K F) (marks j.val)) ∧
    (∀ i j, markedX (φ (mark i j)) =
      algebraMap K F (algebraMap ℚ K ((rankStopSectionZ D pts j.val)⁻¹))) ∧
    (∀ i j, markedY (φ (mark i j)) =
      algebraMap K F (algebraMap ℚ K (rankStopSectionY D pts j.val))) ∧
    (∀ i j, gridAffineX W (φ (mark i j)) = (algebraMap ℚ F (rankStopSectionZ D pts j.val))⁻¹) ∧
    (∀ i j, gridAffineY W (φ (mark i j)) = algebraMap ℚ F (rankStopSectionY D pts j.val)) := by
  intro pts marks
  exact rankStopSectionSingle D hD P free m hm marks label ground inj
    (fun i => Function.surjInv_eq sur _) labels b compat φ cast

#print axioms rankStopSectionSingleActual
#print axioms rankStopSectionSingle
end Q484.Height
