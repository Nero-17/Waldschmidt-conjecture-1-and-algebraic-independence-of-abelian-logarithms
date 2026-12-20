import Q484.HeightFull.ActualPolarLawProduct
import Q484.HeightFull.ActualPolarLawFixed
import Q484.HeightFull.ActualPolarSecant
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

theorem actualPolarLawLocal {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsIntegral T.left]
    (f g h : T ⟶ vectorOpen C (actionPolarOpen e b))
    (proj : ∀ i : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ∃ (P Q : C.pointsOver ℂ)
        (hp : P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
        (hq : Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
        (hr : (-(P+Q)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b),
        i ≫ f = vectorOpenPoint C _ P hp ∧ i ≫ g = vectorOpenPoint C _ Q hq ∧
        i ≫ h = vectorOpenPoint C _ (-(P+Q)) hr)
    (A B : Γ(T.left,⊤))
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
    (∃ i : Over.mk (fieldSpecMap K ℂ) ⟶ T, ev i s ≠ 0 ∧ ev i w ≠ 0 ∧ ev i t = 0 ∧
      ev i r = -ev i s ∧ ev i W = -ev i w) →
    (∃ j : Over.mk (fieldSpecMap K ℂ) ⟶ T, ev j v ≠ 0) → 
    w*(1-A*s*w-B*w^2) = s^3 →
    v*(1-A*t*v-B*v^2) = t^3 →
    IsUnit (1-A*s*(v+w)-B*(v^2+v*w+w^2)) →
    ∃ l c : Γ(T.left,⊤), w=l*s+c ∧ v=l*t+c ∧
      (IsUnit (1+A*l^2+B*l^3) → IsUnit (1-B*c^2) →
        ∃ z : Γ(T.left,⊤), (∃ j, z = c*j) ∧
          ∀ {R : Type} [CommRing R] (φ : Γ(T.left,⊤) →+* R) (m i j k : R),
          φ c*m = φ l → φ s*i = 1 → φ t*j = 1 → φ r*k = 1 →
          -m-i-j-k = φ z) := by
  intro S D s t r w v W first second hs ht unit
  obtain ⟨l,c,hw,hv,hsec,_⟩ := actualPolarSecant A B s w t v hs ht unit
  refine ⟨l,c,hw,hv,?_⟩
  intro lead denom
  obtain ⟨inv,hinv⟩ := lead.exists_right_inv
  let E := 2*A*l*c+3*B*l^2*c
  let U := -E*inv-s-t
  have third : (1+A*l^2+B*l^3)*(s+t+U)+E = 0 := by
    unfold U
    linear_combination -E*hinv
  have hU : U = r := actualPolarLawProduct e b u rep T f g h proj l c U A B coeff
    hw hv lead third first second
  rw [hU] at third
  have root : (1+A*l^2+B*l^3)*s^3+E*s^2+(A*c^2+3*B*l*c^2-l)*s-c*(1-B*c^2)=0 := by
    rw [hw] at hs
    unfold E
    rw [← actualPolarLawExpand]
    linear_combination -hs
  have diff : (1+A*l^2+B*l^3)*(s^2+s*t+t^2)+E*(s+t)+(A*c^2+3*B*l*c^2-l)=0 := by
    rw [hw,hv] at hsec
    unfold E
    linear_combination -hsec
  obtain ⟨prod,pair⟩ := actualPolarLawVieta _ _ _ _ s t r root diff third
  obtain ⟨q,hq⟩ := denom.exists_right_inv
  refine ⟨c * (-(A+2*B*l)*q), ⟨_,rfl⟩, ?_⟩
  intro R inst φ m i j k hm hi hj hk
  have hp := congrArg φ prod
  have hf := congrArg φ pair
  have hd := lead.map φ
  have hq' := congrArg φ hq
  simp only [map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_neg] at hp hf hd hq' ⊢
  exact actualPolarLawFixed (φ A) (φ B) (φ l) (φ c) (φ q) (φ s) (φ t) (φ r)
    m i j k hq' hd hp hf hm hi hj hk

#print axioms actualPolarLawLocal
end Q484.HeightFull
