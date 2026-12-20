import Q484.HeightFull.ActualPolarLawLocal
import Q484.HeightFull.ActualPolarLawUnits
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

theorem actualPolarLawSingleOpen {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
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
    let d := 1-A*s*(v+w)-B*(v^2+v*w+w^2)
    let n := t^2+t*s+s^2+A*v^2
    IsUnit (d * ((d^3+A*n^2*d+B*n^3) * (d^2-B*(w*d-n*s)^2))) →
    ∃ l c z : Γ(T.left,⊤), w=l*s+c ∧ v=l*t+c ∧ (∃ j, z = c*j) ∧
      ∀ {R : Type} [CommRing R] (φ : Γ(T.left,⊤) →+* R) (m i j k : R),
      φ c*m = φ l → φ s*i = 1 → φ t*j = 1 → φ r*k = 1 →
      -m-i-j-k = φ z := by
  intro S D s t r w v W first second hs ht d n hu
  obtain ⟨hd,rest⟩ := (actualPolarLawUnits A B s w t v).2 hu
  obtain ⟨l,c,hw,hv,law⟩ :=
    actualPolarLawLocal e b u rep T f g h proj A B coeff first second hs ht hd
  obtain ⟨L,C₀,h₀,h₁,hN,_⟩ := actualPolarSecant A B s w t v hs ht hd
  obtain ⟨p,hp,_,hp',_⟩ := first
  have st : s ≠ t := fun he => hp ((congrArg (ev p) he).trans hp')
  have eq : l = L := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr st)
    linear_combination h₀ - hw - h₁ + hv
  obtain ⟨lead,den⟩ := rest l c (by rw [eq]; exact hN) hw
  obtain ⟨z,hz,formula⟩ := law lead den
  exact ⟨l,c,z,hw,hv,hz,formula⟩

#print axioms actualPolarLawSingleOpen
end Q484.HeightFull
