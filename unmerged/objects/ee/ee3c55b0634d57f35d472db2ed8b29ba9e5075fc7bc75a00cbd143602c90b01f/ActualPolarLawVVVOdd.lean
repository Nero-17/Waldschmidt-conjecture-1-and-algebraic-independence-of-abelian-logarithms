import Q484.HeightFull.ActualPolarLawVVV
import Q484.HeightFull.ActualPolarLawWitnessSingle
import Q484.HeightFull.ActualVectorAtlasCorrection
import Q484.HeightFull.ActualPolarLawSingleOpen
import Q484.HeightFull.ActualPolarLawWitnessProj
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
open ActualVectorAtlas
theorem actualPolarLawVVVOdd {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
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
    (sum : (h ≫ vectorOpenMap C _) * ((f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _)) = 1) 
    (U : C.variety.left.Opens)
    (L : (pullback C.variety.hom C.variety.hom).Opens)
    (a : L.toScheme ⟶ T.left)
    (first : (a ≫ f.left) ≫ (actionPolarOpen e b).ι = L.ι ≫ pullback.fst C.variety.hom C.variety.hom)
    (second : (a ≫ g.left) ≫ (actionPolarOpen e b).ι = L.ι ≫ pullback.snd C.variety.hom C.variety.hom)
    (nv : (actionPolarOpen e b).toScheme ⟶ (actionPolarOpen e b).toScheme)
    (hv : nv ≫ (actionPolarOpen e b).ι = (actionPolarOpen e b).ι ≫ ((𝟙 C.variety)⁻¹).left)
    (odd : nv.appTop (actionPolarParam e b) = -actionPolarParam e b)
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
    w*(1-A*s*w-B*w^2) = s^3 →
    v*(1-A*t*v-B*v^2) = t^3 →
    let d := 1-A*s*(v+w)-B*(v^2+v*w+w^2)
    let n := t^2+t*s+s^2+A*v^2
    IsUnit (d * ((d^3+A*n^2*d+B*n^3) * (d^2-B*(w*d-n*s)^2))) →
    let pos := a ≫ h.left ≫ nv
    pos ≫ (actionPolarOpen e b).ι = a ≫ ((f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _)).left ∧
    ∃ (l c : Γ(T.left,⊤)) (patch : Correction U (actionPolarOpen e b) (𝟙 C.variety.left) (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom) L),
      patch.first = .inr (a ≫ f.left) ∧ patch.secondInput = .inr (a ≫ g.left) ∧
      w = l*s+c ∧ v = l*t+c ∧ (∃ y, patch.value = a.appTop c*y) ∧
      ∀ {R : Type} [CommRing R] (φ : Γ(L.toScheme,⊤) →+* R) (m i j k : R),
      φ (a.appTop c)*m = φ (a.appTop l) → φ (a.appTop s)*i = 1 →
      φ (a.appTop t)*j = 1 → φ (pos.appTop S)*k = 1 →
      φ patch.value = -m+k-i-j := by
  intro S D s t r w v W hs ht d n hu pos
  have neg : pos.appTop S = -a.appTop (h.left.appTop S) := by
    change nv.appTop S = -S at odd
    change a.appTop (h.left.appTop (nv.appTop S)) = -a.appTop (h.left.appTop S)
    erw [odd,map_neg,map_neg] <;> rfl
  refine ⟨?_,actualPolarLawVVV e b u rep hb T f g h j hf hg origin sum U L a first second
    pos neg A B coeff hs ht hu⟩
  have eq : (h ≫ vectorOpenMap C _) ≫ (𝟙 C.variety)⁻¹ =
      (f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _) := by
    have he := map_neg (restrictPoints C.variety (h ≫ vectorOpenMap C _)) (Additive.ofMul (𝟙 C.variety))
    change Additive.ofMul ((h ≫ vectorOpenMap C _) ≫ (𝟙 C.variety)⁻¹) =
      Additive.ofMul ((h ≫ vectorOpenMap C _) ≫ 𝟙 C.variety)⁻¹ at he
    rw [Category.comp_id] at he
    rw [Additive.ofMul.injective he,eq_inv_of_mul_eq_one_left sum,inv_inv]
  change (a ≫ h.left ≫ nv) ≫ _ = _
  rw [Category.assoc,Category.assoc,hv,← eq]
  change a ≫ h.left ≫ (actionPolarOpen e b).ι ≫ _ = a ≫ (h.left ≫ (actionPolarOpen e b).ι) ≫ _
  rw [Category.assoc h.left]

#print axioms actualPolarLawVVVOdd
end Q484.HeightFull
