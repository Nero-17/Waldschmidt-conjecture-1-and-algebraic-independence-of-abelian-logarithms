import Q484.HeightFull.N7DenseInverse
import Q484.HeightFull.N7DenseUnitInput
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
theorem n7DenseLift23
    (cover : O₀ ⊔ V₀ = ⊤) (dense : Dense (O₀ : Set A.variety.left))
    (uniform : ℂ →+ A.pointsOver ℂ) {S D P Y ζ : ℂ → ℂ}
    (disc : SlopeDisc S D P Y ζ ⊤) (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (onto : Function.Surjective uniform) (kernel : ∀ u, S u = 0 ↔ uniform u = 0)
    (away : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ O₀)
    (laws : N7AtlasInverseLift (A:=A) e W uniform S P Y) :
    N7AtlasWithoutUnit (A:=A) e W uniform S P Y := by
  intro X π d l r hl hr hd i j hi hj glue o ho
  let unitMap := actualBostKernelPoint π V₀ j hj o ho (𝟙_ (Over (Spec (.of K)))) 0
  obtain ⟨m,n,base,invBase,sumRule,chart⟩ := laws X π d l r hl hr hd i j hi hj glue o ho
  have preserved := chart
  obtain ⟨B,c,z,comp,u,v,q,hu,hv,out,O,eq,g,hg,p,hp,f,hf,w,zero,pull⟩ := chart
  obtain ⟨sm,_,_,_,_,_,_,sep⟩ := ActualVectorAtlas.geometry A cover hi hj
  letI : Smooth π.left := sm
  haveI : Smooth X.hom := by rw [← Over.w π]; infer_instance
  letI : IsSeparated X.hom := by rw [Over.w π] at sep; exact sep
  obtain ⟨red,red₂,red₃⟩ := actualAffineCoordinatePowers X
  letI := red₂
  letI := red₃
  obtain ⟨comm,assoc⟩ := actualUUUUniformTests (A:=A) (X:=X) (uniform:=uniform)
    (i:=i) (m:=m) disc simple sumRule π hi onto kernel away dense
  have add := actualBostKernelAtZero (A:=A) (X:=X) (U₀:=O₀) (i:=i) (j:=j)
    π hj o ho m base c z comp u v q hu hv out O eq g hg p hp f hf w zero pull

  let C := Over.mk (fieldSpecMap K ℂ)
  have assocC (x y z : C ⟶ X) : plus m (plus m x y) z = plus m x (plus m y z) := by
    let a := fst (X ⊗ X) X ≫ fst X X
    let b := fst (X ⊗ X) X ≫ snd X X
    let t := snd (X ⊗ X) X
    have h : plus m (plus m a b) t = plus m a (plus m b t) := by
      apply testEq
      simpa only [a,b,t,plus_pre] using assoc
    have hh := congrArg (fun k : (X ⊗ X) ⊗ X ⟶ X => lift (lift x y) z ≫ k) h
    simpa only [a,b,t,plus_pre,← Category.assoc,lift_fst,lift_snd] using hh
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
  refine ⟨m,plus m n correction,base,?_,sumRule,preserved⟩
  apply complexTestOpen _ ⊤ (by simpa using (dense_univ : Dense (Set.univ : Set X.left)))
  intro x _
  have h := congrArg (fun g : X ⟶ X => x ≫ g) cancel
  have t : x ≫ toUnit X = toUnit C := Subsingleton.elim _ _
  rw [plus_pre,← assocC]
  simpa only [plus_pre,Category.comp_id,← Category.assoc,t] using h

theorem n7DenseLiftAtlas23
    (cover : O₀ ⊔ V₀ = ⊤) (dense : Dense (O₀ : Set A.variety.left))
    (uniform : ℂ →+ A.pointsOver ℂ) {S D P Y ζ : ℂ → ℂ}
    (disc : SlopeDisc S D P Y ζ ⊤) (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (onto : Function.Surjective uniform) (kernel : ∀ u, S u = 0 ↔ uniform u = 0)
    (away : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ O₀)
    (laws : N7AtlasInverseLift (A:=A) e W uniform S P Y) :
    N6DenseAtlasLaw (A:=A) e W :=
  n7DenseUnitInput (A:=A) e W cover dense uniform disc simple onto kernel away
    (n7DenseLift23 (A:=A) e W cover dense uniform disc simple onto kernel away laws)

#print axioms n7DenseLiftAtlas23
end
end Q484.HeightFull
