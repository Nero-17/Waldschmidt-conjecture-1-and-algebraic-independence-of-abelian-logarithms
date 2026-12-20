import Q484.HeightFull.VectorCubicPresentation
import Q484.HeightComplex.MarkedSelfEquiv
import Q484.HeightFull.MarkedComplexEmbed
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.AddGraph Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]

private theorem rankArchTriple {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : A.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (y : A.pointsOver ℂ) (P : ellipticTriple W)
    (hp : Normalized (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) P.val) :
    tripleToAffine W P = u y := by
  obtain ⟨Q,hq,i,hi,coord⟩ := rep y
  have hn : Q.val i ≠ 0 := by
    intro h
    apply Q.property.1
    funext j
    rw [coord j,h,zero_mul]
    rfl
  have hm := (hp.mem i).mpr hi
  rw [← hq,tripleToAffine_eq_iff]
  refine ⟨Units.mk0 (P.val i / Q.val i) (div_ne_zero hm hn),?_⟩
  funext j
  change P.val i / Q.val i * Q.val j = P.val j
  rw [coord j,hp.chart i hi j,← mul_assoc,div_mul_cancel₀ _ hn]

variable (g₂ g₃ : L)
local notation "W₁" => (markedShort g₂ g₃)
local notation "C₀" => (((W₁).baseChange L).baseChange ℂ).toAffine
private theorem rankArchAffLaw [(C₀).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (C₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple C₀, tripleToAffine C₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (D : WeierstrassCurve.Affine ℂ) [D.IsElliptic] (hD : D = C₀)
    (x y : A.pointsOver ℂ) (P Q R : ellipticTriple D)
    (hx : Normalized (L := ℂ) (K := L) (I := Fin 3) (x.toMul.left ≫ e) P.val)
    (hy : Normalized (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) Q.val)
    (hr : Normalized (L := ℂ) (K := L) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val) :
    tripleToAffine D R = tripleToAffine D P + tripleToAffine D Q := by
  subst D
  rw [rankArchTriple e u rep _ _ hr,rankArchTriple e u rep _ _ hx,
    rankArchTriple e u rep _ _ hy,map_add]

variable {F : Type} [Field F] [NumberField F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ]
theorem rankArchAff [(W₁).IsElliptic] [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (W₁).a₄ (W₁).a₆))
    (u : A.pointsOver ℂ ≃+ (C₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple C₀, tripleToAffine C₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (φ₀ : A.points →+ (W₁).Point) (inj₀ : Function.Injective φ₀)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1]) :
    ∃ aff : A.pointsOver F →+ ((W₁).baseChange F).Point, Function.Injective aff ∧
    (∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = algebraMap L F (markedX (φ₀ a))) ∧
    (∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = algebraMap L F (markedY (φ₀ a))) ∧
    (∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) := by
  letI := NormedField.induced F ℂ (algebraMap F ℂ) (algebraMap F ℂ).injective
  letI : ((W₁).baseChange F).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ]
    exact (WeierstrassCurve.IsElliptic.isUnit (W:=W₁)).map _
  have eq := (markedComplexCurve (F:=F) g₂ g₃).trans (markedComplexCurve (F:=L) g₂ g₃).symm
  letI : (((W₁).baseChange F).baseChange ℂ).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ]
    exact ((WeierstrassCurve.IsElliptic.isUnit (W:=W₁)).map (algebraMap L F)).map (algebraMap F ℂ)
  have law := vectorCubicLawDescent (A:=A) (F:=F) e W₁ he image rfl rfl rfl
    (rankArchAffLaw e g₂ g₃ u rep _ eq)
  obtain ⟨b,hb⟩ := vectorCubicFieldEquiv (A:=A) (F:=F) e W₁ he image rfl rfl rfl law
  choose R hr hrb using hb
  have chart := (vectorCubicRepChart e b (vectorCubicRepNormalized e b R hr hrb)).1
  have compat (z : A.pointsOver F) (x y : F) (h) (hz : b z = .some x y h) :
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1] := by
    obtain ⟨hy,hx,hy'⟩ := chart z x y h hz
    refine ⟨hy,?_⟩
    funext j
    fin_cases j
    · exact hx
    · exact hy'
    · change pivotRatios e 2 z hy 2 = 1
      unfold pivotRatios
      rw [ratio_diag,map_one,map_one,map_one]
  let base := restrictPoints A.variety (fieldPointArrow L F)
  have xy (a : A.points) : markedX (b (base a)) = algebraMap L F (markedX (φ₀ a)) ∧
      markedY (b (base a)) = algebraMap L F (markedY (φ₀ a)) := by
    by_cases ha : a = 0
    · subst a
      rw [map_zero,map_zero,map_zero]
      simp [markedX,markedY]
    have hne := (map_ne_zero_iff b b.injective).mpr
      ((map_ne_zero_iff base (fieldPoints_injective L F A.variety)).mpr ha)
    have hne' := (map_ne_zero_iff φ₀ inj₀).mpr ha
    cases hp : φ₀ a with
    | zero => exact (hne' hp).elim
    | some x y h =>
      cases hq : b (base a) with
      | zero => exact (hne hq).elim
      | some x' y' h' =>
        obtain ⟨hm,hm'⟩ := compat₀ a x y h hp
        obtain ⟨hn,hn'⟩ := compat (base a) x' y' h' hq
        let τ := IsScalarTower.toAlgHom L L F
        have heq : changeArrow τ ≫ (markedSelfEquiv A.variety a).toMul = (base a).toMul := by
          apply Over.OverMorphism.ext
          change fieldSpecMap L F ≫ fieldSpecMap L L ≫ a.toMul.left = fieldSpecMap L F ≫ a.toMul.left
          rw [markedSelfMap,Category.id_comp]
        have co (j : Fin 3) : algebraMap L F (![x,y,1] j) = ![x',y',1] j := by
          rw [← hm',← hn']
          have hn₂ : (changeArrow τ ≫ (markedSelfEquiv A.variety a).toMul).left
              (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 := by rw [heq]; exact hn
          have ht := change_eval τ _ (markedSelfEquiv A.variety a).toMul hm hn₂
            (e.app (U L 2) (sectionEquiv L 2 (ratio L 2 j)))
          refine ht.trans ?_
          generalize (changeArrow τ ≫ (markedSelfEquiv A.variety a).toMul) = v at hn₂ heq ⊢
          subst v
          rfl
        constructor
        · exact (co 0).symm
        · change 2*y' = algebraMap L F (2*y)
          rw [map_mul,map_ofNat,show y' = algebraMap L F y from (co 1).symm]
  exact ⟨b.toAddMonoidHom,b.injective,fun a => (xy a).1,fun a => (xy a).2,compat⟩
#print axioms rankArchAff
end Q484.HeightFull





