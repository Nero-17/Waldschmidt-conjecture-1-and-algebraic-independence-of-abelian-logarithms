import Q484.HeightFull.RankMilneAffineFraction
import Q484.Crystal.GraphEquality
import Q484.Crystal.GraphExtension
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Crystal Filter
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj CategoryTheory.Obj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3000000
set_option quotPrecheck false
variable {L K : Type} [Field L] [Field K] [Algebra L K] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
local notation "pt" => (⊥ : PrimeSpectrum K)
local notation "V" => (e ⁻¹ᵁ U L 2)

theorem rankMilneAffineCore
    (E : WeierstrassCurve.Affine K) [DecidableEq K]
    (identify : A.pointsOver K ≃+ E.Point)
    (compat : ∀ z x y h, identify z = .some x y h →
        ∃ hy : z.toMul.left pt ∈ V, pivotRatios e 2 z hy = ![x,y,1])
    (f : A.pointsOver K →+ A.pointsOver K) (u : A.variety ⟶ A.variety)
    (hf : ∀ y, (f y).toMul = y.toMul ≫ u)
    (outside : (0 : A.pointsOver K).toMul.left pt ∉ V)
    (poly : ∀ a : Γ(A.variety.left,V), ∃ P : MvPolynomial Bool K,
      ∀ (y : A.pointsOver K) (hy : y.toMul.left pt ∈ V),
        ambientEval _ y.toMul hy a =
          MvPolynomial.eval (fun i : Bool => pivotRatios e 2 y hy (if i then 1 else 0)) P) :
    f = 0 ∨ ∃ P Q : Bool → MvPolynomial Bool K, ∀ᶠ x in cofinite,
      onGraph E P Q x (identify (f (identify.symm x))) := by
  by_cases h : f = 0
  · exact Or.inl h
  right
  have mem (y : A.pointsOver K) (hn : identify y ∈ affineOpen E) :
      y.toMul.left pt ∈ V := by
    cases he : identify y with
    | zero => exact (hn he).elim
    | some x y' hxy => exact (compat y x y' hxy he).choose
  have coord (y : A.pointsOver K) (hy : y.toMul.left pt ∈ V) :
      identify y ∈ affineOpen E ∧
      (fun i : Bool => pivotRatios e 2 y hy (if i then 1 else 0)) = affineCoords E (identify y) := by
    cases he : identify y with
    | zero =>
      have eq : y = 0 := identify.injective (he.trans (map_zero identify).symm)
      subst y
      exact (outside hy).elim
    | some x y' hxy =>
      obtain ⟨_,eq⟩ := compat y x y' hxy he
      refine ⟨(fun h => by cases h),?_⟩
      rw [eq]
      funext i
      cases i <;> rfl
  obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! Hall
    exact h (AddMonoidHom.ext Hall)
  have hy' := mem y (fun eq => hy (by rw [identify.injective (eq.trans (map_zero identify).symm),map_zero]))
  have hu : (y.toMul ≫ u).left pt ∈ V := by
    rw [← hf]
    exact mem (f y) (fun eq => hy (identify.injective (eq.trans (map_zero identify).symm)))
  have one (i : Bool) : ∃ P Q : MvPolynomial Bool K,
      MvPolynomial.eval (affineCoords E (identify y)) Q ≠ 0 ∧
      ∀ z : A.pointsOver K, identify z ∈ affineOpen E →
        MvPolynomial.eval (affineCoords E (identify z)) Q ≠ 0 →
        identify (f z) ∈ affineOpen E ∧ affineCoords E (identify (f z)) i =
          MvPolynomial.eval (affineCoords E (identify z)) P /
          MvPolynomial.eval (affineCoords E (identify z)) Q := by
    let s := e.app (U L 2) (sectionEquiv L 2 (ratio L 2 (if i then (1 : Fin 3) else 0)))
    obtain ⟨a,b,hb,eq⟩ := rankMilneAffineFraction V u ((affine_U L (2 : Fin 3)).preimage e)
      y hy' hu s
    obtain ⟨P,hP⟩ := poly a
    obtain ⟨Q,hQ⟩ := poly b
    refine ⟨P,Q,?_,?_⟩
    · rwa [hQ y hy',(coord y hy').2] at hb
    intro z hz hne
    have hm := mem z hz
    obtain ⟨ht,ht'⟩ := eq z hm (by rwa [hQ z hm,(coord z hm).2])
    revert ht'
    generalize hzu : z.toMul ≫ u = zu at ht ⊢
    have hzu' : zu = (f z).toMul := hzu.symm.trans (hf z).symm
    clear hzu
    subst zu
    intro ht'
    rw [hP z hm,hQ z hm,(coord z hm).2] at ht'
    refine ⟨(coord (f z) ht).1,?_⟩
    rw [← (coord (f z) ht).2]
    exact ht'
  choose P Q hQ eq using one
  have good : ∀ᶠ x in cofinite, x ∈ affineOpen E ∧
      ∀ i, MvPolynomial.eval (affineCoords E x) (Q i) ≠ 0 :=
    affine_good_domain E Q (fun i => ⟨identify y,(coord y hy').1,hQ i⟩)
  refine ⟨P,Q,?_⟩
  filter_upwards [good] with x hx
  obtain ⟨z,rfl⟩ := identify.surjective x
  rw [identify.symm_apply_apply]
  exact ⟨hx.1,hx.2,(eq false z hx.1 (hx.2 false)).1,fun i => (eq i z hx.1 (hx.2 i)).2⟩
#print axioms rankMilneAffineCore
end Q484.HeightFull
