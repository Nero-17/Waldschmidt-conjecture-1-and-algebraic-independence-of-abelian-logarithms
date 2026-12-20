import Q484.HeightFull.ActualPolarLawWitnessProduct
import Q484.HeightFull.ActualPolarLawWitness
import Q484.HeightFull.ActualPolarLawProduct
import Q484.HeightFull.ActualPolarLawThree
import Q484.HeightFull.ActualPolarLawScheme
import Q484.HeightFull.MarkedUnitPointSlope
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open CategoryTheory.Limits
theorem actualPolarLawWitnessOpen {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    [IrreducibleSpace C.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsIntegral T.left]
    (f g h : T ⟶ vectorOpen C (actionPolarOpen e b))
    (j : T ⟶ C.variety ⨯ C.variety) [IsOpenImmersion j.left]
    (hf : j ≫ prod.fst = f ≫ vectorOpenMap C _)
    (hg : j ≫ prod.snd = g ≫ vectorOpenMap C _)
    (origin : ∃ p : Over.mk (fieldSpecMap K ℂ) ⟶ T, p ≫ j = prod.lift (1 : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety) (1 : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety))
    (proj : ∀ i : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ∃ (P Q : C.pointsOver ℂ)
        (hp : P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
        (hq : Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
        (hr : (-(P+Q)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b),
        i ≫ f = vectorOpenPoint C _ P hp ∧ i ≫ g = vectorOpenPoint C _ Q hq ∧
        i ≫ h = vectorOpenPoint C _ (-(P+Q)) hr)
    (l c z A B : Γ(T.left,⊤))
    (coeff : ∀ i : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ev i A = (markedShort g₂ g₃).a₄ ∧ ev i B = (markedShort g₂ g₃).a₆) :
    let S := actionPolarParam e b
    let D := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    let s := f.left.appTop S
    let t := g.left.appTop S
    let r := h.left.appTop S
    let w := f.left.appTop D
    let v := g.left.appTop D
    let W := h.left.appTop D
    w = l*s+c → v = l*t+c →
    IsUnit (1+A*l^2+B*l^3) →
    (1+A*l^2+B*l^3)*(s+t+z) + (2*A*l*c+3*B*l^2*c) = 0 →
    z = r := by
  intro S D s t r w v W hw hv lead third
  let a : C.variety ⟶ C.variety ⨯ C.variety := prod.lift (𝟙 _) (1 : C.variety ⟶ C.variety)
  let d : C.variety ⟶ C.variety ⨯ C.variety := prod.lift (1 : C.variety ⟶ C.variety) (𝟙 _)
  let O := fun k : C.variety ⟶ C.variety ⨯ C.variety => k.left ⁻¹ᵁ j.left.opensRange
  obtain ⟨p₀,h₀⟩ := origin
  have base : ∀ k : C.variety ⟶ C.variety ⨯ C.variety,
      (0 : C.pointsOver ℂ).toMul ≫ k = p₀ ≫ j →
      (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O k := by
    intro k eq
    change ((0 : C.pointsOver ℂ).toMul ≫ k).left (⊥ : PrimeSpectrum ℂ) ∈ Set.range j.left
    rw [eq]
    exact ⟨p₀.left (⊥ : PrimeSpectrum ℂ),rfl⟩
  have liftPoint : ∀ (k : C.variety ⟶ C.variety ⨯ C.variety) (y : C.pointsOver ℂ),
      y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O k →
      ∃ p : Over.mk (fieldSpecMap K ℂ) ⟶ T, p ≫ j = y.toMul ≫ k := by
    intro k y hy
    have hr : Set.range (y.toMul ≫ k).left ⊆ Set.range j.left := by
      rintro _ ⟨x,rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum ℂ) x ⊥]
      exact hy
    let v := IsOpenImmersion.lift j.left (y.toMul ≫ k).left hr
    have hv : v ≫ j.left = (y.toMul ≫ k).left := IsOpenImmersion.lift_fac _ _ _
    have hw : v ≫ T.hom = fieldSpecMap K ℂ := by
      rw [← Over.w j,← Category.assoc,hv]
      exact Over.w (y.toMul ≫ k)
    exact ⟨Over.homMk v hw,Over.OverMorphism.ext hv⟩
  refine actualPolarLawWitnessProduct e b u rep hb T f g h (O a) (O d)
    (base a ?_) (base d ?_) ?_ ?_ proj l c z A B coeff hw hv lead third
  · rw [h₀]
    apply prod.hom_ext <;> simp only [a,Category.assoc,prod.lift_fst,prod.lift_snd,Category.comp_id,MonObj.comp_one] <;> rfl
  · rw [h₀]
    apply prod.hom_ext <;> simp only [d,Category.assoc,prod.lift_fst,prod.lift_snd,Category.comp_id,MonObj.comp_one] <;> rfl
  · intro y hy
    obtain ⟨p,eq⟩ := liftPoint a y hy
    obtain ⟨P,Q,hp,hq,hr,ep,eq',er⟩ := proj p
    have hP : P = y := by
      apply Additive.toMul.injective
      rw [← vectorOpenPoint_fac C _ P hp,← ep,Category.assoc,← hf,← Category.assoc,eq,Category.assoc]
      simp only [a,prod.lift_fst,Category.comp_id]
    have hQ : Q = 0 := by
      apply Additive.toMul.injective
      rw [← vectorOpenPoint_fac C _ Q hq,← eq',Category.assoc,← hg,← Category.assoc,eq,Category.assoc]
      simp only [a,prod.lift_snd,MonObj.comp_one]
      <;> rfl
    subst P
    subst Q
    simp only [add_zero] at hr er
    exact ⟨p,hp,hq,hr,ep,eq',er⟩
  · intro y hy
    obtain ⟨p,eq⟩ := liftPoint d y hy
    obtain ⟨P,Q,hp,hq,hr,ep,eq',er⟩ := proj p
    have hQ : Q = y := by
      apply Additive.toMul.injective
      rw [← vectorOpenPoint_fac C _ Q hq,← eq',Category.assoc,← hg,← Category.assoc,eq,Category.assoc]
      simp only [d,prod.lift_snd,Category.comp_id]
    subst Q
    exact ⟨p,hq,eq'⟩
#print axioms actualPolarLawWitnessOpen
end Q484.HeightFull
