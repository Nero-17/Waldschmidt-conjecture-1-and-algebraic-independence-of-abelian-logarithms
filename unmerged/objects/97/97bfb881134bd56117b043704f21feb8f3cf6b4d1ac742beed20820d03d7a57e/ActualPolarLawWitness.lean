import Q484.HeightFull.ActualPolarLawAffine
import Q484.HeightFull.DescendDense
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

include u in
theorem actualPolarLawWitnessPoint : ∃ a : C.pointsOver ℂ, a ≠ 0 := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq ((markedShort g₂ g₃).a₆) (show 0 < 2 by decide)
  have smooth : (markedShort g₂ g₃).Nonsingular 0 y := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,WeierstrassCurve.Affine.equation_iff]
    have h₃ : (markedShort g₂ g₃).a₃ = 0 := rfl
    simp [h₃,hy]
  refine ⟨u.symm (WeierstrassCurve.Affine.Point.some 0 y smooth),?_⟩
  intro h
  have hh := congrArg u h
  rw [map_zero,u.apply_symm_apply] at hh
  contradiction

include rep in
theorem actualPolarLawWitnessW (y : C.pointsOver ℂ)
    (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b) (hne : y ≠ 0) :
    ev (vectorOpenPoint C _ y hy)
      ((vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)) ≠ 0 := by
  have h₁ := actionPolarLe e b hy
  obtain ⟨P,hP,i,hi,coord⟩ := rep y
  have hz : P.val 2 ≠ 0 := by
    intro h
    apply hne
    apply u.injective
    rw [map_zero,← hP]
    exact Point.toAffine_of_Z_eq_zero h
  change ev (vectorOpenPoint C _ y hy ≫ vectorOpenLE C (actionPolarLe e b)) (-vectorOpenPivotRatio e 2) ≠ 0
  rw [vectorOpenPoint_le,vectorOpenPivot e _ y (vectorOpenPoint_fac C _ y h₁) h₁,neg_ne_zero]
  intro h
  apply hz
  have hc : P.val 2 = P.val 1 * pivotRatios e 1 y h₁ 2 := by
    unfold pivotRatios
    rw [chartEval e 1 y.toMul h₁]
    change P.val 2 = P.val 1 * affineCoord (y.toMul.left ≫ e) 1 h₁ 2
    rw [coord 1,mul_assoc,← affineCoord_mul (y.toMul.left ≫ e) i 1 hi h₁ 2]
    exact coord 2
  rw [hc,h,mul_zero]

include rep in
theorem actualPolarLawWitnessNear [IrreducibleSpace C.variety.left]
    (a : C.pointsOver ℂ) (ha : a ≠ 0) (O : C.variety.left.Opens)
    (ho : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O) :
    ∃ y : C.pointsOver ℂ, y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O ∧ y ≠ 0 := by
  have he (y : C.pointsOver ℂ) : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2 ↔ y ≠ 0 := by
    obtain ⟨P,hP,i,hi,coord⟩ := rep y
    have hn : P.val i ≠ 0 := by
      intro h
      apply P.property.1
      funext j
      rw [coord j,h,zero_mul]
      rfl
    constructor
    · intro hm h
      rw [h,map_zero] at hP
      have hz : P.val 2 ≠ 0 := by
        rw [coord 2]
        exact mul_ne_zero hn ((affineCoord_ne (y.toMul.left ≫ e) i hi 2).mpr hm)
      change Point.toAffine (markedShort g₂ g₃) P.val = 0 at hP
      rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff _ _).mpr P.property) hz] at hP
      contradiction
    · intro hy
      apply (affineCoord_ne (y.toMul.left ≫ e) i hi 2).mp
      intro h
      apply hy
      apply u.injective
      rw [map_zero,← hP]
      exact Point.toAffine_of_Z_eq_zero (by rw [coord 2,h,mul_zero])
  let U₂ := e ⁻¹ᵁ U K 2
  have hI : ((O : Set C.variety.left) ∩ (U₂ : Set C.variety.left)).Nonempty := by
    obtain ⟨irr⟩ := (inferInstance : PreirreducibleSpace C.variety.left)
    obtain ⟨x,_,hx⟩ := irr (O : Set C.variety.left) (U₂ : Set C.variety.left)
      O.isOpen U₂.isOpen ⟨_,Set.mem_univ _,ho⟩ ⟨_,Set.mem_univ _,(he a).mpr ha⟩
    exact ⟨x,hx⟩
  obtain ⟨_,⟨hy,hz⟩,⟨p,rfl⟩⟩ := (descendDense ℂ C.variety).inter_open_nonempty _
    (O.isOpen.inter U₂.isOpen) hI
  exact ⟨Additive.ofMul p,hy,(he (Additive.ofMul p)).mp hz⟩

include rep in
theorem actualPolarLawWitness [IrreducibleSpace C.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    (T : Over (Spec (.of K))) (f g h : T ⟶ vectorOpen C (actionPolarOpen e b))
    (O₁ O₂ : C.variety.left.Opens)
    (ho₁ : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₁)
    (ho₂ : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₂)
    (first : ∀ y : C.pointsOver ℂ, y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₁ →
      ∃ p : Over.mk (fieldSpecMap K ℂ) ⟶ T, ∃ hy hzero hn,
        p ≫ f = vectorOpenPoint C _ y hy ∧ p ≫ g = vectorOpenPoint C _ (0 : C.pointsOver ℂ) hzero ∧
        p ≫ h = vectorOpenPoint C _ (-y) hn)
    (second : ∀ y : C.pointsOver ℂ, y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₂ →
      ∃ p : Over.mk (fieldSpecMap K ℂ) ⟶ T, ∃ hy, p ≫ g = vectorOpenPoint C _ y hy) :
    let s := actionPolarParam e b
    let w := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    (∃ i : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ev i (f.left.appTop s) ≠ 0 ∧ ev i (f.left.appTop w) ≠ 0 ∧ ev i (g.left.appTop s) = 0 ∧
      ev i (h.left.appTop s) = -ev i (f.left.appTop s) ∧ ev i (h.left.appTop w) = -ev i (f.left.appTop w)) ∧
    (∃ j : Over.mk (fieldSpecMap K ℂ) ⟶ T, ev j (g.left.appTop w) ≠ 0) := by
  intro s w
  obtain ⟨a,ha⟩ := actualPolarLawWitnessPoint u
  constructor
  · obtain ⟨y,hy,hne⟩ := actualPolarLawWitnessNear e u rep a ha O₁ ho₁
    obtain ⟨p,hp,hz,hn,he,hg,hh⟩ := first y hy
    refine ⟨p,?_⟩
    change ev (p ≫ f) s ≠ 0 ∧ ev (p ≫ f) w ≠ 0 ∧ ev (p ≫ g) s = 0 ∧
      ev (p ≫ h) s = -ev (p ≫ f) s ∧ ev (p ≫ h) w = -ev (p ≫ f) w
    rw [he,hg,hh]
    have hw := actualPolarLawWitnessW e b u rep y hp hne
    have hw' := actualPolarLawWitnessW e b u rep (-y) hn (neg_ne_zero.mpr hne)
    refine ⟨actionPolarNonzero e b u rep rfl hb y hp hne,hw,?_,?_⟩
    · obtain ⟨h₁,p₀⟩ := markedSelfArchCoords e u rep (0 : ℂ →+ C.pointsOver ℂ)
      change pivotRatios e 1 (0 : C.pointsOver ℂ) h₁ = ![0,1,0] at p₀
      change ev (vectorOpenPoint C _ (0 : C.pointsOver ℂ) hz ≫ vectorOpenLE C (actionPolarLe e b)) (-vectorOpenPivotRatio e 0) = 0
      rw [vectorOpenPoint_le,vectorOpenPivot e _ 0 (vectorOpenPoint_fac C _ 0 h₁) h₁,p₀]
      simp
    obtain ⟨x,Y,q,hq,_,hs,ht⟩ := actualPolarLawAffine e b u rep y hp hw
    obtain ⟨X,Z,k,hk,_,hr,hW⟩ := actualPolarLawAffine e b u rep (-y) hn hw'
    rw [map_neg,hq,WeierstrassCurve.Affine.Point.neg_some] at hk
    obtain ⟨ex,ey⟩ := WeierstrassCurve.Affine.Point.some.inj hk
    have ey' : -Y = Z := by simpa [WeierstrassCurve.Affine.negY,markedShort] using ey
    unfold s w
    exact ⟨hr.trans (by rw [← ex,← ey',hs,div_neg]),hW.trans (by rw [← ey',ht,div_neg])⟩
  · obtain ⟨y,hy,hne⟩ := actualPolarLawWitnessNear e u rep a ha O₂ ho₂
    obtain ⟨p,hp,hg⟩ := second y hy
    refine ⟨p,?_⟩
    change ev (p ≫ g) w ≠ 0
    rw [hg]
    exact actualPolarLawWitnessW e b u rep y hp hne
#print axioms actualPolarLawWitness
end Q484.HeightFull

