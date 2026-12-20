import Q484.HeightFull.ActualUVUUnitPatch
import Q484.HeightFull.ActualBostKernelParam
import Q484.HeightFull.ActualBostKernel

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

theorem unitVUUOrigin {X : D₀} [LocallyOfFiniteType X.hom]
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
    (m : X ⊗ X ⟶ X)
    (B : (X ⊗ X).left.Opens)
    (c : Correction W (actionPolarOpen f d) π.left (fst X X).left (snd X X).left B)
    (a : B.toScheme ⟶ (actionPolarOpen f d).toScheme) (b : B.toScheme ⟶ W.toScheme)
    (ha : c.first = .inr a) (hb : c.secondInput = .inl b)
    (hz : ∃ t, c.value = a.appTop (actionPolarParam f d)*t)
    (z : Γ(B.toScheme,⊤)) (hc : Computes i j c z)
    (hadd : B.ι ≫ m.left = homOfVector b (fun _ : Unit => z) ≫ i) :
    let e := actualBostKernelPoint π (actionPolarOpen f d) j hj o ho (𝟙_ D₀) 0
    Dense (((lift (toUnit X ≫ e) (𝟙 X)).left ⁻¹ᵁ B : X.left.Opens) : Set X.left) →
    ComplexTest (fun p : C₀ ⟶ X => plus m (toUnit C₀ ≫ e) p = p) := by
  intro e hd
  have he : homOfVector ((C₀).hom ≫ o) (fun _ : Unit => 0) ≫ j = (toUnit C₀ ≫ e).left := by
    have hn := actualBostKernelNatural π (actionPolarOpen f d) j hj o ho (toUnit C₀) 0
    rw [map_zero] at hn
    first | exact congrArg (fun t => t.left) hn | exact congrArg (fun t => t.left) hn.symm
  refine unitVUUPatch π.left i j hj e m ((C₀).hom ≫ o) (actionPolarParam f d)
    ?_ ?_ he B hd c a b ha hb hz z hc hadd
  · rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,actualBostKernelParam f d o ho h pivot,map_zero]
  · rw [← he,Category.assoc (homOfVector _ _),← hj.w,← Category.assoc (homOfVector _ _),homOfVector_over]

#print axioms unitVUUOrigin
end
end Q484.HeightFull.ActualVectorAtlas
