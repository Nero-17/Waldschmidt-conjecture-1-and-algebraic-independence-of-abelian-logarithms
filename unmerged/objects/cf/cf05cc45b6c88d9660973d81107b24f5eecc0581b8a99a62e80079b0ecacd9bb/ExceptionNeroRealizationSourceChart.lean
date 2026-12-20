import Q484.Curve.EllipticProjective
import Q484.Crystal.ExceptionNeroRealizationSourceComplex

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Q484.Curve
open WeierstrassCurve WeierstrassCurve.Projective
noncomputable section
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency true

def sourceChartCoord {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G]
    (W : WeierstrassCurve.Projective F) [W.IsElliptic]
    (rep : G → ellipticTriple W)
    (separate : ∀ x y, (rep x).val ≈ (rep y).val → x = y)
    (exhaust : ∀ P : ellipticTriple W, ∃ x, (rep x).val ≈ P.val)
    (plus : ∀ x y, (rep (x+y)).val ≈ W.add (rep x).val (rep y).val) :
    G ≃+ W.toAffine.Point where
  toEquiv := Equiv.ofBijective (fun x => tripleToAffine W (rep x)) (by
    constructor
    · intro x y h
      exact separate x y ((tripleToAffine_eq_iff _ _ _).mp h)
    · intro p
      obtain ⟨P, rfl⟩ := tripleToAffine_surjective W p
      obtain ⟨x, hx⟩ := exhaust P
      exact ⟨x, (tripleToAffine_eq_iff _ _ _).mpr hx⟩)
  map_add' x y := by
    change Point.toAffine W (rep (x+y)).val =
      Point.toAffine W (rep x).val + Point.toAffine W (rep y).val
    rw [Point.toAffine_of_equiv (plus x y)]
    exact Point.toAffine_add ((ellipticTriple_iff _ _).mpr (rep x).property)
      ((ellipticTriple_iff _ _).mpr (rep y).property)

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  [Algebra K ℂ] (W : WeierstrassCurve.Affine K) [W.IsElliptic]

local instance chartElliptic {F : Type} [Field F] [Algebra K F] : (W.baseChange F).toProjective.IsElliptic := by
  change (W.map (algebraMap K F)).IsElliptic
  infer_instance
theorem sourceChartNatural (φ : L →ₐ[K] ℂ)
    (P : ellipticTriple (W.baseChange L).toProjective)
    (Q : ellipticTriple (W.baseChange ℂ).toProjective)
    (h : Q.val ≈ φ ∘ P.val) :
    Affine.Point.map (W' := W) φ (tripleToAffine (W.baseChange L).toProjective P) =
      tripleToAffine (W.baseChange ℂ).toProjective Q := by
  have hp := (ellipticTriple_iff (W.baseChange L).toProjective P.val).mpr P.property
  have hq := (ellipticTriple_iff (W.baseChange ℂ).toProjective Q.val).mpr Q.property
  have hm : (W.baseChange ℂ).toProjective.Nonsingular (φ ∘ P.val) := by
    obtain ⟨u, hu⟩ := h
    rw [← hu] at hq
    exact (nonsingular_smul _ u.isUnit).mp hq
  change Affine.Point.map (W' := W) φ (Point.toAffine (W.baseChange L).toProjective P.val) =
    Point.toAffine (W.baseChange ℂ).toProjective Q.val
  rw [Point.toAffine_of_equiv h]
  by_cases hz : P.val 2 = 0
  · have hz' : (φ ∘ P.val) 2 = 0 := by simp [hz]
    rw [Point.toAffine_of_Z_eq_zero hz, Point.toAffine_of_Z_eq_zero hz', map_zero]
  · have hz' : (φ ∘ P.val) 2 ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hz
    rw [Point.toAffine_of_Z_ne_zero hp hz, Point.toAffine_of_Z_ne_zero hm hz']
    simp [Affine.Point.map, Function.comp_apply]

theorem sourceChart [NumberField K] (Y : AbelianVariety K)
    (rep : fieldRows Y.variety L → ellipticTriple (W.baseChange L).toProjective)
    (repC : fieldRows Y.variety ℂ → ellipticTriple (W.baseChange ℂ).toProjective)
    (separate : ∀ x y, (rep x).val ≈ (rep y).val → x = y)
    (exhaust : ∀ P : ellipticTriple (W.baseChange L).toProjective, ∃ x, (rep x).val ≈ P.val)
    (plus : ∀ x y, (rep (x+y)).val ≈ (W.baseChange L).toProjective.add (rep x).val (rep y).val)
    (base : ∀ (φ : L →ₐ[K] ℂ) x,
      (repC (restrictPoints Y.variety (receivingArrow φ) x)).val ≈ φ ∘ (rep x).val) :
    ∀ (φ : L →ₐ[K] ℂ) x,
      tripleToAffine (W.baseChange ℂ).toProjective
        (repC (restrictPoints Y.variety (receivingArrow φ) x)) =
      Affine.Point.map (W' := W) φ
        (sourceChartCoord (W.baseChange L).toProjective rep separate exhaust plus x) := by
  intro φ x
  exact (sourceChartNatural W φ (rep x) _ (base φ x)).symm

#print axioms sourceChart
end
end Q484.Crystal.NeroFirstCopy



