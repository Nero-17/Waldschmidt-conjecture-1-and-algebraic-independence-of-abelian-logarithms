import Q484.HeightFull.ActualPolarLawVVV
import Q484.HeightFull.ActualBostKernelInstalled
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

open AlgebraicGeometry.AffineSpace MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj
set_option Elab.async false
set_option maxHeartbeats 4200000
theorem actualBostKernelInstalledVVV {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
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
    (α : K) (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet α b))
    (hz : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (pivot : pivotRatios e 1 (0 : C.pointsOver ℂ) hz = ![0,1,0])
    (o : Spec (.of K) ⟶ (actionPolarOpen e b).toScheme)
    (ho : o ≫ (actionPolarOpen e b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left)
    (U : C.variety.left.Opens)
    (L : (pullback C.variety.hom C.variety.hom).Opens)
    (a : L.toScheme ⟶ T.left)
    (first : (a ≫ f.left) ≫ (actionPolarOpen e b).ι = L.ι ≫ pullback.fst C.variety.hom C.variety.hom)
    (second : (a ≫ g.left) ≫ (actionPolarOpen e b).ι = L.ι ≫ pullback.snd C.variety.hom C.variety.hom)
    (pos : L.toScheme ⟶ (actionPolarOpen e b).toScheme)
    (neg : pos.appTop (actionPolarParam e b) = -a.appTop (h.left.appTop (actionPolarParam e b)))

    {X : Scheme.{0}} (π : X ⟶ C.variety.left)
    (i₀ : 𝔸(Unit; U.toScheme) ⟶ X) (j₀ : 𝔸(Unit; (actionPolarOpen e b).toScheme) ⟶ X)
    (hj : IsPullback (𝔸(Unit; (actionPolarOpen e b).toScheme) ↘ (actionPolarOpen e b).toScheme)
      j₀ (actionPolarOpen e b).ι π)
    (p : Spec (.of K) ⟶ L.toScheme)
    (hp : p ≫ L.ι = (CartesianMonoidalCategory.lift (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety)
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety)).left)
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
    ∃ (l c : Γ(T.left,⊤)) (patch : Correction U (actionPolarOpen e b) (𝟙 C.variety.left) (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom) L),
      patch.first = .inr (a ≫ f.left) ∧ patch.secondInput = .inr (a ≫ g.left) ∧
      w = l*s+c ∧ v = l*t+c ∧ (∃ y, patch.value = a.appTop c*y) ∧
      (∀ {R : Type} [CommRing R] (φ : Γ(L.toScheme,⊤) →+* R) (m i j k : R),
      φ (a.appTop c)*m = φ (a.appTop l) → φ (a.appTop s)*i = 1 →
      φ (a.appTop t)*j = 1 → φ (pos.appTop S)*k = 1 →
      φ patch.value = -m+k-i-j) ∧
    let Y := Over.mk (π ≫ C.variety.hom)
    ∀ (proj : Y ⟶ C.variety), proj.left = π →
    let N := (pairBase π C.variety.hom) ⁻¹ᵁ L
    ∀ (m : Y ⊗ Y ⟶ Y), m ≫ proj = (fst Y Y ≫ proj) * (snd Y Y ≫ proj) →
    let a := IsOpenImmersion.lift L.ι (N.ι ≫ pairBase π C.variety.hom)
      (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)
    (∃ z, Computes i₀ j₀ (pullCorrection π C.variety.hom (L := N) patch a
      (IsOpenImmersion.lift_fac _ _ _)) z ∧
      N.ι ≫ m.left = homOfVector (a ≫ pos) (fun _ : Unit => z) ≫ j₀) →
    ∀ [GrpObj Y] [IsCommMonObj Y] [IsMonHom proj] [LocallyOfFiniteType Y.hom]
      [QuasiCompact Y.hom] [IsSeparated Y.hom] [Smooth proj.left] [Surjective proj.left],
    (∀ (T : Over (Spec (.of K))) (x y : T ⟶ Y), x * y = plus m x y) →
    ∃ E : VectorExtension C, E.total = Y ∧ E.degree = 1 ∧ HEq E.projection proj := by
  intro S D s t r w v W hs ht d n hu
  obtain ⟨l,c,patch,hf₀,hg₀,hw,hv,hc,law⟩ :=
    actualPolarLawVVV e b u rep hb T f g h j hf hg origin sum U L a first second pos neg A B coeff hs ht hu
  refine ⟨l,c,patch,hf₀,hg₀,hw,hv,hc,law,?_⟩
  exact actualBostKernelInstalled (A:=C) (U:=U) (V:=actionPolarOpen e b) (i:=i₀) (j:=j₀)
    π hj o ho L patch (a ≫ f.left) (a ≫ g.left) pos hf₀ hg₀ first p hp
    (actualBostKernelVVV e α b he image hz pivot o ho a f.left l c patch.value hw hc)

#print axioms actualBostKernelInstalledVVV
end Q484.HeightFull

