import Q484.HeightFull.ActualUVUTest
import Q484.HeightFull.ActualVectorAtlasGroupShared
import Q484.HeightFull.ActualUVUUnitAxis
open Q484.Curve WeierstrassCurve.Projective Q484.Height Q484.Height.MarkedProjection
open CategoryTheory.Limits Q484.AddGraph Q484.Main
open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AffineSpace Q484.Geometry
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddChange Q484.AddSection
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
set_option quotPrecheck false
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)

local notation "σ" => A.variety.hom

variable {E : Scheme.{0}} (π : E ⟶ A.variety.left)
local notation "X₀" => (Over.mk (π ≫ σ))
local notation "P₀" => (pairBase π σ)
theorem unitVUUSharedAxis {L : (pullback σ σ).Opens} [LocallyOfFiniteType (X₀).hom]
    (f : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion f] (d : K)
    (h : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ f ⁻¹ᵁ U K 1)
    (pivot : pivotRatios f 1 (0 : A.pointsOver ℂ) h = ![0,1,0])
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (uniform : A.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = uniform y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ f) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ f) i hi j)
    [IrreducibleSpace A.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ d)
    (i : 𝔸(Unit; (f ⁻¹ᵁ U K 2).toScheme) ⟶ E)
    (j : 𝔸(Unit; (actionPolarOpen f d).toScheme) ⟶ E)
    (hi : IsPullback (𝔸(Unit; (f ⁻¹ᵁ U K 2).toScheme) ↘ (f ⁻¹ᵁ U K 2).toScheme) i (f ⁻¹ᵁ U K 2).ι π)
    (hj : IsPullback (𝔸(Unit; (actionPolarOpen f d).toScheme) ↘ (actionPolarOpen f d).toScheme)
      j (actionPolarOpen f d).ι π)
    (o : Spec (.of K) ⟶ (actionPolarOpen f d).toScheme)
    (ho : o ≫ (actionPolarOpen f d).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
    (k : K) (he : f ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range f = ↑(vectorCubicSet k d))
    (v : L.toScheme ⟶ (actionPolarOpen f d).toScheme) (u : L.toScheme ⟶ (f ⁻¹ᵁ U K 2).toScheme)
    (hv : v ≫ (actionPolarOpen f d).ι = L.ι ≫ pullback.fst σ σ)
    (hu : u ≫ (f ⁻¹ᵁ U K 2).ι = L.ι ≫ pullback.snd σ σ)
    (outL : L.toScheme ⟶ (f ⁻¹ᵁ U K 2).toScheme)
    (houtL : outL ≫ (f ⁻¹ᵁ U K 2).ι = L.ι ≫ (fst A.variety A.variety * snd A.variety A.variety).left) :
    let O := ((f ⁻¹ᵁ U K 2) ⊓ actionPolarOpen f d : A.variety.left.Opens)
    let pr : X₀ ⟶ A.variety := Over.homMk π rfl
    let e := actualBostKernelPoint pr (actionPolarOpen f d) j hj o ho (𝟙_ D₀) 0
    let F := (lift (toUnit X₀ ≫ e) (𝟙 X₀)).left ≫ P₀
    Dense ((F ⁻¹ᵁ L : E.Opens) : Set E) →
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ L.toScheme)
      (c : BaseCorrection (f ⁻¹ᵁ U K 2) (actionPolarOpen f d) σ B),
      p ≫ L.ι = B.ι ∧ (∀ z : Spec (.of ℂ) ⟶ L.toScheme, z.appTop (v.appTop (actionPolarParam f d)) = 0 → ∃ t : Spec (.of ℂ) ⟶ B.toScheme, t ≫ B.ι = z ≫ L.ι) ∧ Dense ((F ⁻¹ᵁ B : E.Opens) : Set E) ∧
      (p ≫ outL) ≫ (f ⁻¹ᵁ U K 2).ι = B.ι ≫ (fst A.variety A.variety * snd A.variety A.variety).left ∧
      OnPatch (actionPolarParam f d) (fst A.variety A.variety * snd A.variety A.variety).left
        (actualUUUTest (A:=A) O (pullback.fst σ σ) (pullback.snd σ σ))
        (actualUUUSlope (A:=A) O (pullback.fst σ σ) (pullback.snd σ σ) uniform) c (.inl (p ≫ outL)) ∧
      ∀ (proj : X₀ ⟶ A.variety) (unit : 𝟙_ D₀ ⟶ X₀) (m : X₀ ⊗ X₀ ⟶ X₀),
        proj.left = π → unit.left = homOfVector o (fun _ : Unit => 0) ≫ j →
        m ≫ proj = (fst X₀ X₀ ≫ proj) * (snd X₀ X₀ ≫ proj) →
        (∃ z, Computes i j (pullCorrection π σ (L := P₀ ⁻¹ᵁ B) c
            (IsOpenImmersion.lift B.ι ((P₀ ⁻¹ᵁ B).ι ≫ P₀)
              (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property))
            (IsOpenImmersion.lift_fac _ _ _)) z ∧
          (P₀ ⁻¹ᵁ B).ι ≫ m.left =
            homOfVector ((IsOpenImmersion.lift B.ι ((P₀ ⁻¹ᵁ B).ι ≫ P₀)
              (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)) ≫ p ≫ outL)
              (fun _ : Unit => z) ≫ i) →
        ComplexTest (fun t : C₀ ⟶ X₀ => plus m (toUnit C₀ ≫ unit) t = t) := by
  intro O pr e F hd
  obtain ⟨B,p,c,hp,hv',hu',⟨t,ht⟩,chord,mem⟩ := actualVUUAxis f k d he image v u hv hu (actualAffinePivotRatio f 0) (actualAffinePivotRatio f 1)
  have dn : Dense ((F ⁻¹ᵁ B : E.Opens) : Set E) := by
    refine axisDense (X:=X₀) F L B _ hd ?_ mem
    intro q r hr
    have eq : F ≫ pullback.fst σ σ = (toUnit X₀ ≫ e).left ≫ π := by
      unfold F pairBase
      rw [Category.assoc,pullback.lift_fst,← Category.assoc]
      exact congrArg (fun g : X₀ ⟶ X₀ => g.left ≫ π) (lift_fst (toUnit X₀ ≫ e) (𝟙 X₀))
    have proj : (toUnit X₀ ≫ e).left ≫ π = (1 : X₀ ⟶ A.variety).left := by
      have hpr : e ≫ pr = 1 := Over.OverMorphism.ext (actualBostKernelProjection pr _ j hj o ho _ 0)
      change ((toUnit X₀ ≫ e) ≫ pr).left = _
      rw [Category.assoc,hpr,MonObj.comp_one]
    have hro : r ≫ v = (C₀).hom ≫ o := by
      apply (cancel_mono (actionPolarOpen f d).ι).mp
      rw [Category.assoc,hv,← Category.assoc,hr,Category.assoc,eq,proj,actualBostKernelOrigin _ o ho]
      exact congrArg (fun g => g.left) (MonObj.comp_one (M := A.variety) q)
    have hz := congrArg (fun a => a.appTop (actionPolarParam f d)) hro
    simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,actualBostKernelParam f d o ho h pivot,map_zero] at hz
    exact hz
  refine ⟨B,p,c,hp,mem,dn,?_,?_,?_⟩
  · rw [Category.assoc,houtL,← Category.assoc,hp]
  · exact actualVUUTest f d uniform rep hb c (p ≫ v) (p ≫ u) (p ≫ outL) hv' hu' chord (fst A.variety A.variety * snd A.variety A.variety).left
  intro proj unit m hpr heq base output
  obtain ⟨z,hc,hm⟩ := output
  have hpj : proj = pr := Over.OverMorphism.ext hpr
  have hue : unit = e := by
    apply Over.OverMorphism.ext
    change unit.left = homOfVector ((𝟙_ D₀).hom ≫ o) (fun _ : Unit => 0) ≫ j
    change unit.left = homOfVector (𝟙 _ ≫ o) (fun _ : Unit => 0) ≫ j
    rw [Category.id_comp,heq]
  rw [hpj] at base
  rw [hue]
  let g := IsOpenImmersion.lift B.ι ((P₀ ⁻¹ᵁ B).ι ≫ P₀)
    (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)
  have hg : g ≫ B.ι = (P₀ ⁻¹ᵁ B).ι ≫ P₀ := IsOpenImmersion.lift_fac _ _ _
  have hout : (g ≫ p ≫ outL) ≫ (f ⁻¹ᵁ U K 2).ι = ((P₀ ⁻¹ᵁ B).ι ≫ m.left) ≫ π := by
    rw [hm,Category.assoc (homOfVector _ _),← hi.w,← Category.assoc (homOfVector _ _),homOfVector_over]
  refine unitVUUOriginOutput f d h pivot pr i j hj o ho m (P₀ ⁻¹ᵁ B) (pullCorrection π σ (L := P₀ ⁻¹ᵁ B) c g hg) (g ≫ p ≫ v) (g ≫ p ≫ u) ?_ ?_ ?_ z hc (g ≫ p ≫ outL) hout ?_ hm dn
  · simp only [pullCorrection,hv',restrictInput]
  · simp only [pullCorrection,hu',restrictInput]
  · refine ⟨g.appTop t,?_⟩
    simp only [pullCorrection,ht,map_mul,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
  · intro q
    have hpr : e ≫ pr = 1 := Over.OverMorphism.ext (actualBostKernelProjection pr _ j hj o ho _ 0)
    have hh : plus m (toUnit C₀ ≫ e) q ≫ pr = q ≫ pr := by
      unfold plus
      rw [Category.assoc,base,MonObj.comp_mul,← Category.assoc,lift_fst,
        ← Category.assoc (lift _ _),lift_snd,Category.assoc,hpr,MonObj.comp_one,one_mul]
    exact congrArg (fun g => g.left) hh
#print axioms unitVUUSharedAxis
end
end Q484.HeightFull.ActualVectorAtlas

