import Q484.HeightFull.ActualUVUUnitOrigin
import Q484.HeightFull.ActualPolarLawChart
import Q484.HeightFull.ActualPolarLawPull
open Q484.AddGraph Q484.Main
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

theorem unitVUUFormula {X : D₀} [LocallyOfFiniteType X.hom]
    (f : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion f] (d : K)
    (h : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ f ⁻¹ᵁ U K 1)
    (pivot : pivotRatios f 1 (0 : A.pointsOver ℂ) h = ![0,1,0])
    {W : A.variety.left.Opens}
    (π : X ⟶ A.variety) (i : 𝔸(Unit; W.toScheme) ⟶ X.left)
    (j : 𝔸(Unit; (actionPolarOpen f d).toScheme) ⟶ X.left)
    (hj : IsPullback (𝔸(Unit; (actionPolarOpen f d).toScheme) ↘ (actionPolarOpen f d).toScheme)
      j (actionPolarOpen f d).ι π.left)
    (o : Spec (.of K) ⟶ (actionPolarOpen f d).toScheme)
    (ho : o ≫ (actionPolarOpen f d).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
    (hi : IsPullback (𝔸(Unit; W.toScheme) ↘ W.toScheme) i W.ι π.left)
    (k : K) (hf : f ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range f = ↑(vectorCubicSet k d))
    (B : (X ⊗ X).left.Opens)
    (a : B.toScheme ⟶ (actionPolarOpen f d).toScheme) (b : B.toScheme ⟶ W.toScheme)
    (ha : a ≫ (actionPolarOpen f d).ι = (B.ι ≫ (fst X X).left) ≫ π.left)
    (hb : b ≫ W.ι = (B.ι ≫ (snd X X).left) ≫ π.left)
    (x y : Γ(W.toScheme,⊤)) :
    let s := a.appTop (actionPolarParam f d)
    let w := a.appTop ((vectorOpenLE A (actionPolarLe f d)).left.appTop (-vectorOpenPivotRatio f 2))
    ∃ D : Γ(B.toScheme,⊤), (∀ (φ : Γ(B.toScheme,⊤) →+* ℂ), φ s = 0 → φ D = 1) ∧
      (IsUnit D → ∃ (c : Correction W (actionPolarOpen f d) π.left (fst X X).left (snd X X).left B)
        (z : Γ(B.toScheme,⊤)), c.first = .inr a ∧ c.secondInput = .inl b ∧
        Computes i j c z ∧ (∃ t, c.value = s*t) ∧
        (∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (l r : ℂ),
          l*(φ s - φ (b.appTop x)*φ w) = -1-φ (b.appTop y)*φ w → φ s*r = 1 →
          -l-r = φ c.value) ∧
        ∀ (m : X ⊗ X ⟶ X), B.ι ≫ m.left = homOfVector b (fun _ : Unit => z) ≫ i →
          let e := actualBostKernelPoint π (actionPolarOpen f d) j hj o ho (𝟙_ D₀) 0
          Dense (((lift (toUnit X ≫ e) (𝟙 X)).left ⁻¹ᵁ B : X.left.Opens) : Set X.left) →
          ComplexTest (fun p : C₀ ⟶ X => plus m (toUnit C₀ ≫ e) p = p)) := by
  intro s w
  obtain ⟨v,hv,t,ht⟩ := actualPolarLawChart f k d hf image
  have hw : w = s^2*a.appTop v := by
    dsimp only [w,s]
    rw [hv,map_mul,map_pow]
  have hd : ∃ t', a.appTop v = s*t' := by
    refine ⟨a.appTop t,?_⟩
    rw [ht,map_mul]
    rfl
  refine ⟨1-b.appTop x*s*a.appTop v,?_,?_⟩
  · intro φ hs
    simp [hs]
  intro hu
  obtain ⟨q,hq,law⟩ := actualPolarLawPull s w (a.appTop v) (b.appTop x) (b.appTop y) hw hd hu
  let c : Correction W (actionPolarOpen f d) π.left (fst X X).left (snd X X).left B :=
    ⟨.inr a,.inl b,ha,hb,q⟩
  obtain ⟨z,hz⟩ := computePatch i j hi hj c
  refine ⟨c,z,rfl,rfl,hz,hq,fun φ l r => law φ l r,?_⟩
  intro m hm
  exact unitVUUOrigin f d h pivot π i j hj o ho m B c a b rfl rfl hq z hz hm

#print axioms unitVUUFormula
end
end Q484.HeightFull.ActualVectorAtlas
