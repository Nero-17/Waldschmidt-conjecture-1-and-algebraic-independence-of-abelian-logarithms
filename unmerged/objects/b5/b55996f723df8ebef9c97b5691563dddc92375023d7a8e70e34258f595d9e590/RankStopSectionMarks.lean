import Q484.HeightFull.RankStopActualWaveRead
import Q484.HeightFull.GridAffineValue
import Q484.SingleCrystal.WindowBettiOnto
import Q484.HeightFull.AbscissaPoint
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

noncomputable def rankStopSectionZ (P : I → G) (i : I) : ℚ :=
  (bernardiX (P i) + (D.b₂ : ℚ)/12)⁻¹

theorem rankStopSectionX (P : G) (hp : P ≠ 0) :
    gridAffineX W (weierstrassBasePoint W F (rankFrameImage D hD K P)) =
      algebraMap K F (algebraMap ℚ K (bernardiX P + (D.b₂ : ℚ)/12)) := by
  have hx (Q : (W).Point) : gridAffineX W (weierstrassBasePoint W F Q) =
      algebraMap K F (markedX Q) := by
    cases Q with
    | zero => exact (map_zero _).symm
    | some => rfl
  rw [hx,rankFrameImage_X D hD K P hp]

theorem rankStopSectionReciprocal (P : I → G) (hp : ∀ i, P i ≠ 0) (i : I) :
    (gridAffineX W (weierstrassBasePoint W F (rankFrameImage D hD K (P i))))⁻¹ =
      algebraMap ℚ F (rankStopSectionZ D P i) := by
  rw [rankStopSectionX D hD (P i) (hp i),rankStopSectionZ,map_inv₀]
  have e : (algebraMap K F).comp (algebraMap ℚ K) = algebraMap ℚ F := Subsingleton.elim _ _
  exact congrArg Inv.inv (DFunLike.congr_fun e _)

theorem rankStopSectionMarks {A : AbelianVariety K} (P : I → G) (hp : ∀ i, P i ≠ 0)
    (marks : I → A.points) (label : ∀ i : I, upperMarks i → A.points)
    (ground : A.points →+ (W).Point) (inj : Function.Injective ground)
    (hmarks : ∀ i, ground (marks i) = rankFrameImage D hD K (P i))
    (labels : ∀ i j, ground (label i j) = rankFrameImage D hD K (P j.val))
    (b : A.pointsOver L ≃+ Point ((W).baseChange L))
    (compat : ∀ y, b (restrictPoints A.variety (fieldPointArrow K L) y) =
      abscissaPoint W (algebraMap K L) (ground y))
    (φ : A.pointsOver F → Point ((W).baseChange F))
    (cast : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ y) =
      b (towerPoints K F L A.variety y)) :
    let mark := fun i j => restrictPoints A.variety (fieldPointArrow K F) (label i j)
    (∀ i j, mark i j = restrictPoints A.variety (fieldPointArrow K F) (marks j.val)) ∧
    (∀ i j, markedX (φ (mark i j)) =
      algebraMap K F (algebraMap ℚ K ((rankStopSectionZ D P j.val)⁻¹))) ∧
    (∀ i j, (gridAffineX W (φ (mark i j)))⁻¹ = algebraMap ℚ F (rankStopSectionZ D P j.val)) := by
  intro mark
  have hmark (i : I) (j : upperMarks i) :
      mark i j = restrictPoints A.variety (fieldPointArrow K F) (marks j.val) := by
    unfold mark
    rw [inj ((labels i j).trans (hmarks j.val).symm)]
  have hx (i : I) (j : upperMarks i) : markedX (φ (mark i j)) =
      algebraMap K F (algebraMap ℚ K ((rankStopSectionZ D P j.val)⁻¹)) := by
    have tower : towerArrow K F L ≫ fieldPointArrow K F = fieldPointArrow K L := by
      apply Over.OverMorphism.ext
      exact Over.w (towerArrow K F L)
    have baseEq : towerPoints K F L A.variety (mark i j) =
        restrictPoints A.variety (fieldPointArrow K L) (label i j) := by
      change Additive.ofMul (towerArrow K F L ≫ fieldPointArrow K F ≫ (label i j).toMul) =
        Additive.ofMul (fieldPointArrow K L ≫ (label i j).toMul)
      rw [← Category.assoc,tower]
    have mapX (Q : Point ((W).baseChange F)) :
        algebraMap F L (markedX Q) =
          markedX (Point.map (W' := W) (IsScalarTower.toAlgHom K F L) Q) := by
      cases Q with
      | zero => exact map_zero _
      | some => rfl
    have baseX (Q : (W).Point) : markedX (abscissaPoint W (algebraMap K L) Q) =
        algebraMap K L (markedX Q) := by
      cases Q with
      | zero => exact (map_zero _).symm
      | some => rfl
    apply (algebraMap F L).injective
    rw [mapX,cast,baseEq,compat,baseX,labels,rankFrameImage_X D hD K _ (hp _),
      ← IsScalarTower.algebraMap_apply K F L,rankStopSectionZ,inv_inv]
  refine ⟨hmark,hx,?_⟩
  intro i j
  have same (Q : Point ((W).baseChange F)) : gridAffineX W Q = markedX Q := by cases Q <;> rfl
  rw [same,hx,map_inv₀,map_inv₀,inv_inv]
  exact DFunLike.congr_fun (Subsingleton.elim ((algebraMap K F).comp (algebraMap ℚ K))
    (algebraMap ℚ F)) _
theorem rankStopSectionMarksTower {A : AbelianVariety K} (P : I → G) (hp : ∀ i, P i ≠ 0)
    (marks : I → A.points) (label : ∀ i : I, upperMarks i → A.points)
    (ground : A.points →+ (W).Point) (inj : Function.Injective ground)
    (hmarks : ∀ i, ground (marks i) = rankFrameImage D hD K (P i))
    (labels : ∀ i j, ground (label i j) = rankFrameImage D hD K (P j.val))
    (b : A.pointsOver L ≃+ Point ((W).baseChange L))
    (compat : ∀ y, b (restrictPoints A.variety (fieldPointArrow K L) y) =
      abscissaPoint W (algebraMap K L) (ground y))
    (fields : ℕ → IntermediateField K L) (n : ℕ) [DecidableEq ↥(fields n)]
    (φ : A.pointsOver ↥(fields n) → Point ((W).baseChange ↥(fields n)))
    (cast : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K ↥(fields n) L) (φ y) =
      b (towerPoints K ↥(fields n) L A.variety y)) :
    let mark := fun i j => restrictPoints A.variety (fieldPointArrow K ↥(fields n)) (label i j)
    (∀ i j, mark i j = restrictPoints A.variety (fieldPointArrow K ↥(fields n)) (marks j.val)) ∧
    (∀ i j, markedX (φ (mark i j)) =
      algebraMap K ↥(fields n) (algebraMap ℚ K ((rankStopSectionZ D P j.val)⁻¹))) ∧
    (∀ i j, (gridAffineX W (φ (mark i j)))⁻¹ = algebraMap ℚ ↥(fields n) (rankStopSectionZ D P j.val)) := by
  exact rankStopSectionMarks D hD P hp marks label ground inj hmarks labels b compat φ cast

theorem rankStopSectionG₂ :
    let Wbase : WeierstrassCurve ℚ := D.map (Int.castRingHom ℚ)
    algebraMap ℚ F (Wbase.c₄/12) =
      algebraMap K F (algebraMap ℚ K ((D.c₄ : ℚ)/12)) := by
  intro Wbase
  have e : (algebraMap K F).comp (algebraMap ℚ K) = algebraMap ℚ F := Subsingleton.elim _ _
  unfold Wbase
  rw [WeierstrassCurve.map_c₄]
  exact (DFunLike.congr_fun e ((D.c₄ : ℚ)/12)).symm

#print axioms rankStopSectionMarksTower
#print axioms rankStopSectionG₂
#print axioms rankStopSectionMarks
#print axioms rankStopSectionReciprocal
end Q484.Height
