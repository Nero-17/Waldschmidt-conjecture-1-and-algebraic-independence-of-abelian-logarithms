import Q484.HeightFull.ActualUVUUnitOrigin
import Q484.HeightFull.ActualUVUAxis
open CategoryTheory.Limits Q484.AddGraph Q484.Main
open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AffineSpace Q484.Geometry
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddChange Q484.AddSection
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
set_option quotPrecheck false
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)

local notation "σ" => A.variety.hom

theorem axisDense {X : D₀} [LocallyOfFiniteType X.hom]
    {T : Scheme.{0}} (F : X.left ⟶ T) (L B : T.Opens)
    (s : Γ(L.toScheme,⊤))
    (hd : Dense ((F ⁻¹ᵁ L : X.left.Opens) : Set X.left))
    (zero : ∀ (p : C₀ ⟶ X) (z : (C₀).left ⟶ L.toScheme), z ≫ L.ι = p.left ≫ F → z.appTop s = 0)
    (mem : ∀ z : Spec (.of ℂ) ⟶ L.toScheme, z.appTop s = 0 →
        ∃ t : Spec (.of ℂ) ⟶ B.toScheme, t ≫ B.ι = z ≫ L.ι) :
    Dense ((F ⁻¹ᵁ B : X.left.Opens) : Set X.left) := by
  have dn := complexTestOpen (T:=X) (fun p => p.left (⊥ : PrimeSpectrum ℂ) ∈ F ⁻¹ᵁ L)
    (F ⁻¹ᵁ L) hd (fun _ h => h)
  intro x
  apply closure_mono _ (dn x)
  rintro _ ⟨⟨p,hp⟩,rfl⟩
  have incl : Set.range (p.left ≫ F) ⊆ Set.range L.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    have hy : y = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim (show PrimeSpectrum ℂ from y) (⊥ : PrimeSpectrum ℂ)
    rw [hy]
    exact hp
  let z := IsOpenImmersion.lift L.ι (p.left ≫ F) incl
  have hz : z ≫ L.ι = p.left ≫ F := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨t,ht⟩ := mem z (zero p z hz)
  change (p.left ≫ F) (⊥ : PrimeSpectrum ℂ) ∈ B
  rw [← hz,← ht]
  exact (t (⊥ : PrimeSpectrum ℂ)).property

variable {E : Scheme.{0}} (π : E ⟶ A.variety.left)
local notation "X₀" => (Over.mk (π ≫ σ))
local notation "P₀" => (pairBase π σ)
theorem unitVUUAxis {L : (pullback σ σ).Opens} [LocallyOfFiniteType (X₀).hom]
    (f : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion f] (d : K)
    (h : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ f ⁻¹ᵁ U K 1)
    (pivot : pivotRatios f 1 (0 : A.pointsOver ℂ) h = ![0,1,0])
    {W : A.variety.left.Opens}
    (i : 𝔸(Unit; W.toScheme) ⟶ E)
    (j : 𝔸(Unit; (actionPolarOpen f d).toScheme) ⟶ E)
    (hj : IsPullback (𝔸(Unit; (actionPolarOpen f d).toScheme) ↘ (actionPolarOpen f d).toScheme)
      j (actionPolarOpen f d).ι π)
    (o : Spec (.of K) ⟶ (actionPolarOpen f d).toScheme)
    (ho : o ≫ (actionPolarOpen f d).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
    (k : K) (he : f ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range f = ↑(vectorCubicSet k d))
    (v : L.toScheme ⟶ (actionPolarOpen f d).toScheme) (u : L.toScheme ⟶ W.toScheme)
    (hv : v ≫ (actionPolarOpen f d).ι = L.ι ≫ pullback.fst σ σ)
    (hu : u ≫ W.ι = L.ι ≫ pullback.snd σ σ)
    (x y : Γ(W.toScheme,⊤)) :
    let pr : X₀ ⟶ A.variety := Over.homMk π rfl
    let e := actualBostKernelPoint pr (actionPolarOpen f d) j hj o ho (𝟙_ D₀) 0
    let F := (lift (toUnit X₀ ≫ e) (𝟙 X₀)).left ≫ P₀
    Dense ((F ⁻¹ᵁ L : E.Opens) : Set E) →
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ L.toScheme)
      (c : BaseCorrection W (actionPolarOpen f d) σ B),
      p ≫ L.ι = B.ι ∧ Dense ((F ⁻¹ᵁ B : E.Opens) : Set E) ∧
      ∀ (g : (P₀ ⁻¹ᵁ B).toScheme ⟶ B.toScheme)
        (hg : g ≫ B.ι = (P₀ ⁻¹ᵁ B).ι ≫ P₀)
        (m : X₀ ⊗ X₀ ⟶ X₀) (z : Γ((P₀ ⁻¹ᵁ B).toScheme,⊤)),
        Computes i j (pullCorrection π σ (L := P₀ ⁻¹ᵁ B) c g hg) z →
        (P₀ ⁻¹ᵁ B).ι ≫ m.left = homOfVector (g ≫ p ≫ u) (fun _ : Unit => z) ≫ i →
        ComplexTest (fun t : C₀ ⟶ X₀ => plus m (toUnit C₀ ≫ e) t = t) := by
  intro pr e F hd
  obtain ⟨B,p,c,hp,hv',hu',⟨t,ht⟩,_,mem⟩ := actualVUUAxis f k d he image v u hv hu x y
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
  refine ⟨B,p,c,hp,dn,?_⟩
  intro g hg m z hc hm
  refine unitVUUOrigin f d h pivot pr i j hj o ho m _ _ (g ≫ p ≫ v) (g ≫ p ≫ u) ?_ ?_ ?_ z hc hm dn
  · simp only [pullCorrection,hv',restrictInput]
  · simp only [pullCorrection,hu',restrictInput]
  · refine ⟨g.appTop t,?_⟩
    simp only [pullCorrection,ht,map_mul,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
#print axioms unitVUUAxis
end
end Q484.HeightFull.ActualVectorAtlas
