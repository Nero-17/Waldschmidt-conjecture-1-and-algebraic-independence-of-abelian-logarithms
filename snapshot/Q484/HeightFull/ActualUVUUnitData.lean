import Q484.HeightFull.ActualUVUUnitAxis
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

variable {E : Scheme.{0}} (π : E ⟶ A.variety.left)
local notation "X₀" => (Over.mk (π ≫ σ))
local notation "P₀" => (pairBase π σ)
theorem unitVUUData {L : (pullback σ σ).Opens} [LocallyOfFiniteType (X₀).hom]
    (f : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion f] (d : K)
    (h : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ f ⁻¹ᵁ U K 1)
    (pivot : pivotRatios f 1 (0 : A.pointsOver ℂ) h = ![0,1,0])
    {W : A.variety.left.Opens}
    (i : 𝔸(Unit; W.toScheme) ⟶ E)
    (j : 𝔸(Unit; (actionPolarOpen f d).toScheme) ⟶ E)
    (hi : IsPullback (𝔸(Unit; W.toScheme) ↘ W.toScheme) i W.ι π)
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
      ∀ (proj : X₀ ⟶ A.variety) (unit : 𝟙_ D₀ ⟶ X₀) (m : X₀ ⊗ X₀ ⟶ X₀),
        proj.left = π → unit.left = homOfVector o (fun _ : Unit => 0) ≫ j →
        m ≫ proj = (fst X₀ X₀ ≫ proj) * (snd X₀ X₀ ≫ proj) →
        ∀ out : B.toScheme ⟶ W.toScheme,
        (∃ z, Computes i j (pullCorrection π σ (L := P₀ ⁻¹ᵁ B) c
            (IsOpenImmersion.lift B.ι ((P₀ ⁻¹ᵁ B).ι ≫ P₀)
              (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property))
            (IsOpenImmersion.lift_fac _ _ _)) z ∧
          (P₀ ⁻¹ᵁ B).ι ≫ m.left =
            homOfVector ((IsOpenImmersion.lift B.ι ((P₀ ⁻¹ᵁ B).ι ≫ P₀)
              (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)) ≫ out)
              (fun _ : Unit => z) ≫ i) →
        ComplexTest (fun t : C₀ ⟶ X₀ => plus m (toUnit C₀ ≫ unit) t = t) := by
  intro pr e F hd
  obtain ⟨B,p,c,hp,dense,law⟩ := unitVUUAxis π f d h pivot i j hj o ho k he image v u hv hu x y hd
  refine ⟨B,p,c,hp,dense,?_⟩
  intro proj unit m hpr heq base out output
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
  refine law g hg m z hc (g ≫ out) ?_ base hm
  rw [hm,Category.assoc (homOfVector _ _),← hi.w,
    ← Category.assoc (homOfVector _ _),homOfVector_over]

#print axioms unitVUUData
end
end Q484.HeightFull.ActualVectorAtlas
