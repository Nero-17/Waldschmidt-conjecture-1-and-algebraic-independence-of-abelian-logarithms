import Q484.HeightFull.RankStopSectionGen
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
    [Field K] [NumberField K] [DecidableEq K] [Field F] [NumberField F] [DecidableEq F]
    [Algebra K F] [Field L] [CharZero L] [Algebra K L] [DecidableEq L]
    [Algebra F L] [IsScalarTower K F L]
    (D : WeierstrassCurve.Affine ℤ) (hD : D.Δ ≠ 0)
local notation "W" => markedShort (algebraMap ℚ K ((D.c₄ : ℚ)/12)) (algebraMap ℚ K ((D.c₆ : ℚ)/216))
local notation "G" => (D.map (Int.castRingHom ℚ)).Point

theorem rankStopSectionRowsCast {A : AbelianVariety K} (P : I → G) (free : LinearIndependent ℤ P)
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
    let g₂ := algebraMap ℚ K ((D.c₄ : ℚ)/12)
    let t := algebraMap ℚ K ∘ rankStopSectionY D pts
    let z₀ := algebraMap ℚ K ∘ rankStopSectionZ D pts
    (∀ i j, (gridAffineX W (φ (mark i j)))⁻¹ = algebraMap K F (z₀ j.val)) ∧
    (∀ i j, gridAffineY W (φ (mark i j)) = algebraMap K F (t j.val)) ∧
    algebraMap K F g₂ = algebraMap ℚ F ((D.map (Int.castRingHom ℚ)).c₄/12) ∧
    algebraMap K F ∘ t = algebraMap ℚ F ∘ rankStopSectionY D pts ∧
    algebraMap K F ∘ z₀ = algebraMap ℚ F ∘ rankStopSectionZ D pts ∧
    (∀ i j, (gridAffineX W (φ (mark i j)))⁻¹ = algebraMap ℚ F (rankStopSectionZ D pts j.val)) := by
  intro pts marks mark
  obtain ⟨he,hx,hy,hX,hY⟩ := rankStopSectionSingleActual D hD P free m hm label ground inj sur labels b compat φ cast
  obtain ⟨hg,ht,hz⟩ := rankStopSectionGenCast (K:=K) (F:=F) D P m
  refine ⟨he,hx,hy,?_⟩
  intro g₂ t z₀
  have hi (i : I) (j : upperMarks i) :
      (gridAffineX W (φ (mark i j)))⁻¹ = algebraMap ℚ F (rankStopSectionZ D pts j.val) :=
    (congrArg Inv.inv (hX i j)).trans (inv_inv _)
  exact ⟨fun i j => (hi i j).trans (congrFun hz j.val).symm,
    fun i j => (hY i j).trans (congrFun ht j.val).symm,hg,ht,hz,hi⟩

#print axioms rankStopSectionRowsCast
end Q484.Height
