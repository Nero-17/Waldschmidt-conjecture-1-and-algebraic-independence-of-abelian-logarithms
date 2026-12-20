import Q484.HeightFull.ActualBostKernelCorrection
import Q484.HeightFull.ActualBostKernelParam

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
open MonoidalCategory CartesianMonoidalCategory Q484.Geometry ActualVectorAtlas
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddChange Q484.AddSection
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
set_option Elab.async false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
  {X : Over (Spec (.of K))} (π : X ⟶ A.variety) {U₀ : A.variety.left.Opens}
variable {V₀ : A.variety.left.Opens}
variable {i : 𝔸(Unit; U₀.toScheme) ⟶ X.left} {j : 𝔸(Unit; (V₀).toScheme) ⟶ X.left}
  (hj : IsPullback (𝔸(Unit; (V₀).toScheme) ↘ (V₀).toScheme) j (V₀).ι π.left)
  (o : Spec (.of K) ⟶ (V₀).toScheme) (ho : o ≫ (V₀).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)


theorem actualBostKernelAtZero
    (m : X ⊗ X ⟶ X) (base : m ≫ π = (fst X X ≫ π) * (snd X X ≫ π))
    {B : (X ⊗ X).left.Opens}
    (c : Correction U₀ V₀ π.left (fst X X).left (snd X X).left B)
    (r : Γ(B.toScheme,⊤)) (comp : Computes i j c r)
    (u v q : B.toScheme ⟶ (V₀).toScheme)
    (hu : c.first = .inr u) (hv : c.secondInput = .inr v)
    (out : B.ι ≫ m.left = homOfVector q (fun _ : Unit => r) ≫ j)
    (O : (A.variety ⊗ A.variety).left.Opens) (eq : B = (lift (fst X X ≫ π) (snd X X ≫ π)).left ⁻¹ᵁ O)
    (g : B.toScheme ⟶ O.toScheme) (hg : g ≫ O.ι = B.ι ≫ (lift (fst X X ≫ π) (snd X X ≫ π)).left)
    (p : Spec (.of K) ⟶ O.toScheme) (hp : p ≫ O.ι = (lift (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)).left)
    (f : O.toScheme ⟶ (V₀).toScheme) (hf : f ≫ (V₀).ι = O.ι ≫ (fst A.variety A.variety).left)
    (z : Γ(O.toScheme,⊤)) (atZero : ∀ t : Spec (.of K) ⟶ O.toScheme, t ≫ f = o → t.appTop z = 0)
    (pull : c.value = g.appTop z)
    (T : Over (Spec (.of K))) (x y : Γ(T.left,⊤)) :
    actualBostKernelPoint π V₀ j hj o ho T (x+y) = plus m (actualBostKernelPoint π V₀ j hj o ho T x) (actualBostKernelPoint π V₀ j hj o ho T y) := by
  have pf : p ≫ f = o := by
    apply (cancel_mono (V₀).ι).mp
    calc
      (p ≫ f) ≫ V₀.ι = p ≫ f ≫ V₀.ι := Category.assoc _ _ _
      _ = p ≫ O.ι ≫ (fst A.variety A.variety).left := congrArg (p ≫ ·) hf
      _ = (p ≫ O.ι) ≫ (fst A.variety A.variety).left := (Category.assoc _ _ _).symm
      _ = (lift (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)).left ≫ (fst A.variety A.variety).left :=
        congrArg (· ≫ (fst A.variety A.variety).left) hp
      _ = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left := congrArg (fun t : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety => t.left) (lift_fst (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety))
      _ = o ≫ V₀.ι := ho.symm
  have zero := atZero p pf
  refine actualBostKernelAdd (A:=A) (X:=X) (V:=V₀) (U:=U₀) (i:=i) (j:=j) π hj o ho m base c r comp u v q hu hv out ?_ T x y
  intro D v₁ v₂
  simp only [pull]
  exact actualBostKernelOriginPair (A:=A) (X:=X) (V:=V₀) (j:=j) π hj o ho O B eq g hg z p hp zero D v₁ v₂

#print axioms actualBostKernelAtZero
theorem actualBostKernelAtZeroValue
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (h : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (pivot : pivotRatios e 1 (0 : A.pointsOver ℂ) h = ![0,1,0])
    (origin : Spec (.of K) ⟶ (actionPolarOpen e b).toScheme)
    (hh : origin ≫ (actionPolarOpen e b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
    {D : Scheme.{0}} (point : D ⟶ (actionPolarOpen e b).toScheme)
    (l d z : Γ(D,⊤))
    (line : point.appTop ((vectorOpenLE A (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2))
      = l * point.appTop (actionPolarParam e b) + d)
    (corr : ∃ k, z = d * k)
    : ∀ t : Spec (.of K) ⟶ D, t ≫ point = origin → t.appTop z = 0 := by
  intro t ht
  exact actualBostKernelCorrection e a b he image origin
    (actualBostKernelParam e b origin hh h pivot) t point ht l d z line corr

#print axioms actualBostKernelAtZeroValue
end Q484.HeightFull


