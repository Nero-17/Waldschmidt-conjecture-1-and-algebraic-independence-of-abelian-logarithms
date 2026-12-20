import Q484.HeightFull.N7DenseUnit
import Q484.HeightFull.N6DenseAtlasSupply
import Q484.HeightFull.ActualUUUUniformTests
import Q484.HeightFull.ActualBostKernelAtZero
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas Q484.Crystal Q484.AddChange Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option quotPrecheck false
section
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (W : WeierstrassCurve.Affine K)
local notation "O₀" => (e ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen e W.a₆)
local notation "I₀" => (O₀ ⊓ V₀ : A.variety.left.Opens)
local notation "p₁" => (𝔸(Unit; (O₀).toScheme) ↘ (O₀).toScheme)
local notation "p₂" => (𝔸(Unit; (V₀).toScheme) ↘ (V₀).toScheme)

open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.Obj
open Q484.Height Q484.Height.IntegralTorus Q484.Height.MarkedProjection

open Q484.HeightGrid
def N7AtlasInverseLift (uniform : ℂ →+ A.pointsOver ℂ) (S P Y : ℂ → ℂ) : Prop :=
  ∀ (X : Over (Spec (.of K))) (π : X ⟶ A.variety)
    (d : Γ((I₀).toScheme,⊤))
    (l : (I₀).toScheme ⟶ (O₀).toScheme) (r : (I₀).toScheme ⟶ (V₀).toScheme)
    (hl : l ≫ (O₀).ι = (I₀).ι) (hr : r ≫ (V₀).ι = (I₀).ι)
    (hd : d * r.appTop (actionPolarParam e W.a₆) = 1)
    (i : 𝔸(Unit; (O₀).toScheme) ⟶ X.left) (j : 𝔸(Unit; (V₀).toScheme) ⟶ X.left)
    (hi₀ : IsPullback p₁ i (O₀).ι π.left)
    (hj : IsPullback p₂ j (V₀).ι π.left)
    (glue : picGeoGlueFirst O₀ V₀ ≫ i = second O₀ V₀ d ≫ j)

  (o : Spec (.of K) ⟶ (V₀).toScheme)
  (ho : o ≫ (V₀).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
    , ∃ (m : X ⊗ X ⟶ X) (n : X ⟶ X),
    m ≫ π = (CartesianMonoidalCategory.fst X X ≫ π) * (CartesianMonoidalCategory.snd X X ≫ π) ∧
    n ≫ π = π⁻¹ ∧
    (∀ {x y : (Over.mk (fieldSpecMap K ℂ)) ⟶ X} {u v a b : ℂ},
      readU (A:=A) (X:=X) O₀ i uniform x u a → readU (A:=A) (X:=X) O₀ i uniform y v b →
      S u ≠ 0 → S v ≠ 0 → S (u+v) ≠ 0 → P u ≠ P v →
      readU (A:=A) (X:=X) O₀ i uniform (plus m x y) (u+v) (a+b-coverSlope P Y u v)) ∧
    ∃ (B : (X ⊗ X).left.Opens)
      (c : Correction O₀ V₀ π.left (fst X X).left (snd X X).left B)
      (z : Γ(B.toScheme,⊤)) (_ : Computes i j c z)
      (u v q : B.toScheme ⟶ (V₀).toScheme),
      c.first = .inr u ∧ c.secondInput = .inr v ∧
      B.ι ≫ m.left = homOfVector q (fun _ : Unit => z) ≫ j ∧
      ∃ (O : (A.variety ⊗ A.variety).left.Opens),
        B = (lift (fst X X ≫ π) (snd X X ≫ π)).left ⁻¹ᵁ O ∧
        ∃ (g : B.toScheme ⟶ O.toScheme),
          g ≫ O.ι = B.ι ≫ (lift (fst X X ≫ π) (snd X X ≫ π)).left ∧
          ∃ (p : Spec (.of K) ⟶ O.toScheme),
            p ≫ O.ι = (lift (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)
              (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)).left ∧
            ∃ (f : O.toScheme ⟶ (V₀).toScheme),
              f ≫ (V₀).ι = O.ι ≫ (fst A.variety A.variety).left ∧
              ∃ (w : Γ(O.toScheme,⊤)),
                (∀ t : Spec (.of K) ⟶ O.toScheme, t ≫ f = o → t.appTop w = 0) ∧
                c.value = g.appTop w

theorem n7DenseInverse
    (cover : O₀ ⊔ V₀ = ⊤) (dense : Dense (O₀ : Set A.variety.left))
    (uniform : ℂ →+ A.pointsOver ℂ) {S D P Y ζ : ℂ → ℂ}
    (disc : SlopeDisc S D P Y ζ ⊤) (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (onto : Function.Surjective uniform) (kernel : ∀ u, S u = 0 ↔ uniform u = 0)
    (away : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ O₀)
    (laws : N7AtlasInverseLift (A:=A) e W uniform S P Y) :
    N6DenseAtlasLaw (A:=A) e W := by
  intro X π d l r hl hr hd i j hi hj glue o ho
  let unitMap := actualBostKernelPoint π V₀ j hj o ho (𝟙_ (Over (Spec (.of K)))) 0
  obtain ⟨m,n,base,invBase,sumRule,B,c,z,comp,u,v,q,hu,hv,out,O,eq,g,hg,p,hp,f,hf,w,zero,pull⟩ :=
    laws X π d l r hl hr hd i j hi hj glue o ho
  obtain ⟨sm,_,_,_,_,_,_,sep⟩ := ActualVectorAtlas.geometry A cover hi hj
  letI : Smooth π.left := sm
  haveI : Smooth X.hom := by rw [← Over.w π]; infer_instance
  obtain ⟨comm,assoc⟩ := actualUUUUniformTests (A:=A) (X:=X) (uniform:=uniform)
    (i:=i) (m:=m) disc simple sumRule π hi onto kernel away dense
  have add := actualBostKernelAtZero (A:=A) (X:=X) (U₀:=O₀) (i:=i) (j:=j)
    π hj o ho m base c z comp u v q hu hv out O eq g hg p hp f hf w zero pull

  rw [Over.w π] at sep
  letI : IsSeparated X.hom := sep
  obtain ⟨red,red₂,red₃⟩ := actualAffineCoordinatePowers X
  letI := red₂
  letI := red₃
  let C := Over.mk (fieldSpecMap K ℂ)
  have he : unitMap ≫ π = 1 :=
    Over.OverMorphism.ext (actualBostKernelProjection π V₀ j hj o ho _ 0)
  have heC : (toUnit C ≫ unitMap) ≫ π = 1 := by
    rw [Category.assoc,he,MonObj.comp_one]
  have idem : plus m unitMap unitMap = unitMap := by
    simpa only [zero_add] using (add (𝟙_ (Over (Spec (.of K)))) 0 0).symm
  have idemC : plus m (toUnit C ≫ unitMap) (toUnit C ≫ unitMap) = toUnit C ≫ unitMap := by
    rw [← plus_pre,idem]
  have commC (x y : C ⟶ X) : plus m x y = plus m y x := by
    have h : plus m (fst X X) (snd X X) = plus m (snd X X) (fst X X) := by
      apply testEq
      simpa only [plus_pre] using comm
    simpa only [plus_pre,lift_fst,lift_snd] using
      congrArg (fun b : X ⊗ X ⟶ X => lift x y ≫ b) h
  have assocC (x y z : C ⟶ X) : plus m (plus m x y) z = plus m x (plus m y z) := by
    let a := fst (X ⊗ X) X ≫ fst X X
    let b := fst (X ⊗ X) X ≫ snd X X
    let t := snd (X ⊗ X) X
    have h : plus m (plus m a b) t = plus m a (plus m b t) := by
      apply testEq
      simpa only [a,b,t,plus_pre] using assoc
    have hh := congrArg (fun k : (X ⊗ X) ⊗ X ⟶ X => lift (lift x y) z ≫ k) h
    simpa only [a,b,t,plus_pre,← Category.assoc,lift_fst,lift_snd] using hh
  have unitC := n7DenseUnit (A:=A) (X:=X) (uniform:=uniform) (i:=i) (m:=m)
    disc sumRule π hi onto kernel away dense unitMap heC base idemC commC assocC
  have unitTest : ComplexTest (fun x : C ⟶ X => plus m (toUnit C ≫ unitMap) x = x) :=
    complexTestOpen _ ⊤ (by simpa using (dense_univ : Dense (Set.univ : Set X.left)))
      (fun x _ => unitC x)
  have inKernel : plus m (𝟙 X) n ≫ π = 1 := by
    rw [plus,Category.assoc,base,MonObj.comp_mul,← Category.assoc,
      ← Category.assoc (lift _ _) (snd _ _),lift_fst,lift_snd,Category.id_comp,invBase,mul_inv_cancel]
  obtain ⟨a,ha⟩ := (actualBostKernelExact π V₀ j hj o ho X (plus m (𝟙 X) n)).mp inKernel
  let correction := actualBostKernelPoint π V₀ j hj o ho X (-a)
  have zeroX : actualBostKernelPoint π V₀ j hj o ho X 0 = toUnit X ≫ unitMap := by
    unfold unitMap
    rw [actualBostKernelNatural,map_zero]
  have cancel : plus m (plus m (𝟙 X) n) correction = toUnit X ≫ unitMap := by
    rw [← ha]
    unfold correction
    rw [← add,add_neg_cancel,zeroX]
  refine ⟨unitMap,m,plus m n correction,base,comm,assoc,unitTest,?_,add⟩
  apply complexTestOpen _ ⊤ (by simpa using (dense_univ : Dense (Set.univ : Set X.left)))
  intro x _
  have h := congrArg (fun g : X ⟶ X => x ≫ g) cancel
  have t : x ≫ toUnit X = toUnit C := Subsingleton.elim _ _
  rw [plus_pre,← assocC]
  simpa only [plus_pre,Category.comp_id,← Category.assoc,t] using h

#print axioms n7DenseInverse
end
end Q484.HeightFull

