import Q484.HeightFull.ActualPolarLawProjection
import Q484.HeightFull.ActualPolarLawVVVPull
import Q484.HeightFull.ActualPolarLawVVVOpen
import Q484.HeightFull.ActualPolarLawNeighborhood
import Q484.HeightFull.ActualPolarLawVVVGeo
import Q484.HeightFull.ActualPolarLawGeoOdd
import Q484.HeightFull.ActualPolarLawVVVOdd
import Q484.HeightFull.ActualPolarLawLiftBoth
import Q484.HeightFull.ActualOriginCoordinateOdd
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
open Q484.Crystal
theorem actualPolarLawVVVProduct {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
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
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (U : C.variety.left.Opens)
    (L : (pullback C.variety.hom C.variety.hom).Opens)
    (a : L.toScheme ⟶ T.left)
    {X P : Scheme.{0}} (p : P ⟶ X) (A₀ B₀ : Γ(X,⊤))
    (F G : X ⟶ (actionPolarOpen e b).toScheme)
    (base : X ⟶ pullback C.variety.hom C.variety.hom)
    (hF : F ≫ (actionPolarOpen e b).ι = base ≫ pullback.fst C.variety.hom C.variety.hom)
    (hG : G ≫ (actionPolarOpen e b).ι = base ≫ pullback.snd C.variety.hom C.variety.hom)
    (m : T.left ⟶ X)
    (left : f.left ≫ (actionPolarOpen e b).ι = (m ≫ base) ≫ pullback.fst C.variety.hom C.variety.hom)
    (right : g.left ≫ (actionPolarOpen e b).ι = (m ≫ base) ≫ pullback.snd C.variety.hom C.variety.hom)
    (ha : a ≫ m ≫ base = L.ι)
    (coeff₀ : ∀ i : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ev i (m.appTop A₀) = (markedShort g₂ g₃).a₄ ∧ ev i (m.appTop B₀) = (markedShort g₂ g₃).a₆) :
    let A := m.appTop A₀
    let B := m.appTop B₀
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
    let s₀ := F.appTop S
    let w₀ := F.appTop D
    let t₀ := G.appTop S
    let v₀ := G.appTop D
    p.appTop s₀ = 0 → p.appTop w₀ = 0 → p.appTop t₀ = 0 → p.appTop v₀ = 0 →
    let d₀ := 1-A₀*s₀*(v₀+w₀)-B₀*(v₀^2+v₀*w₀+w₀^2)
    let n₀ := t₀^2+t₀*s₀+s₀^2+A₀*v₀^2
    let H := d₀ * ((d₀^3+A₀*n₀^2*d₀+B₀*n₀^3) * (d₀^2-B₀*(w₀*d₀-n₀*s₀)^2))
    let M := X.basicOpen H
    (∃ x : P ⟶ M.toScheme, x ≫ M.ι = p) ∧
    ∀ (q : T.left ⟶ M.toScheme),
    q ≫ M.ι = m →
    ∃ pos : L.toScheme ⟶ (actionPolarOpen e b).toScheme,
    pos ≫ (actionPolarOpen e b).ι = a ≫ ((f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _)).left ∧
    ∃ (l c : Γ(T.left,⊤)) (patch : Correction U (actionPolarOpen e b) (𝟙 C.variety.left) (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom) L),
      patch.first = .inr (a ≫ f.left) ∧ patch.secondInput = .inr (a ≫ g.left) ∧
      w = l*s+c ∧ v = l*t+c ∧ (∃ y, patch.value = a.appTop c*y) ∧
      ∀ {R : Type} [CommRing R] (φ : Γ(L.toScheme,⊤) →+* R) (m i j k : R),
      φ (a.appTop c)*m = φ (a.appTop l) → φ (a.appTop s)*i = 1 →
      φ (a.appTop t)*j = 1 → φ (pos.appTop S)*k = 1 →
      φ patch.value = -m+k-i-j := by
  intro A B S D s t r w v W hs ht d n s₀ w₀ t₀ v₀ hp hw hq hv d₀ n₀ H M
  refine ⟨(actualPolarLawNeighborhood p A₀ B₀ s₀ w₀ t₀ v₀ hp hw hq hv).1,?_⟩
  intro q eq
  have hqf : f.left ≫ (actionPolarOpen e b).ι =
      (q ≫ M.ι ≫ base) ≫ pullback.fst C.variety.hom C.variety.hom := by
    rw [← Category.assoc q M.ι base,eq,left]
  have hqg : g.left ≫ (actionPolarOpen e b).ι =
      (q ≫ M.ι ≫ base) ≫ pullback.snd C.variety.hom C.variety.hom := by
    rw [← Category.assoc q M.ι base,eq,right]
  have hqa : a ≫ q ≫ M.ι ≫ base = L.ι := by
    rw [← Category.assoc q M.ι base,eq,ha]
  obtain ⟨mf,mg,first,second⟩ := actualPolarLawProjection C.variety.hom
    (actionPolarOpen e b) base F G hF hG H q f.left g.left hqf hqg L a hqa
  have mf' : m ≫ F = f.left := by rw [← eq]; exact mf
  have mg' : m ≫ G = g.left := by rw [← eq]; exact mg
  exact (actualPolarLawVVVPull e b u rep hb T f g h j hf hg origin sum he U L a
    first second p A₀ B₀ F G m mf' mg' coeff₀ hs ht hp hw hq hv).2 q eq

#print axioms actualPolarLawVVVProduct
end Q484.HeightFull
