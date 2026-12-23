import Q484.Geometry.Abelian
import Q484.AddGraph.ChartEval
import Q484.AddGraph.ChartGen
import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem n7AffineEvalRealize {K L : Type} [Field K] [Field L] [Algebra K L]
    (Y : Over (Spec (.of K))) (V : Y.left.Opens) (hV : IsAffineOpen V)
    (φ : Γ(Y.left,V) →ₐ[K] L) :
    ∃ y : Over.mk (fieldSpecMap K L) ⟶ Y,
      ∃ hy : y.left (⊥ : PrimeSpectrum L) ∈ V, ambientEval V y hy = φ := by
  let g := CommRingCat.ofHom φ.toRingHom
  have base : (Spec.map g ≫ hV.fromSpec) ≫ Y.hom = fieldSpecMap K L := by
    rw [Category.assoc, sectionAlgebra_fromSpec (A := Y) V hV, ← Spec.map_comp]
    unfold fieldSpecMap
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact φ.commutes a
  let y : Over.mk (fieldSpecMap K L) ⟶ Y := Over.homMk (Spec.map g ≫ hV.fromSpec) base
  have hy : y.left (⊥ : PrimeSpectrum L) ∈ V := by
    change Spec.map g (⊥ : PrimeSpectrum L) ∈ hV.fromSpec ⁻¹ᵁ V
    rw [hV.fromSpec_preimage_self]
    trivial
  have recover : CommRingCat.ofHom (ambientEval V y hy).toRingHom = g := by
    apply Spec.map_injective
    apply (cancel_mono hV.fromSpec).mp
    exact ambientEval_fromSpec V y hy hV
  refine ⟨y,hy,?_⟩
  apply AlgHom.ext
  intro a
  exact ConcreteCategory.congr_hom recover a

theorem n7ChartPointRealization {I K : Type} [Field K] (L : Type) [NormedField L]
    [Algebra K L] (A : AbelianVariety K)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j : I) :
    let V := f ⁻¹ᵁ U K j
    let d := fun k : I => f.app (U K j) (sectionEquiv K j (ratio K j k))
    let T := {v : I → L | ∃ (P : A.pointsOver L) (h : inChart (P.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (P.toMul.left ≫ f) j h k}
    Function.Surjective (MvPolynomial.aeval (R := K) d) ∧
    (∀ φ : Γ(A.variety.left,V) →ₐ[K] L,
      ∃ (P : A.pointsOver L) (h : inChart (P.toMul.left ≫ f) j),
        ∀ k, φ (d k) = affineCoord (P.toMul.left ≫ f) j h k) ∧
    (∀ (P : A.pointsOver L) (h : inChart (P.toMul.left ≫ f) j),
      ∃ φ : Γ(A.variety.left,V) →ₐ[K] L,
        ∀ k, φ (d k) = affineCoord (P.toMul.left ≫ f) j h k) ∧
    T = Set.range (fun φ : Γ(A.variety.left,V) →ₐ[K] L => fun k => φ (d k)) := by
  intro V d T
  have forward (φ : Γ(A.variety.left,V) →ₐ[K] L) :
      ∃ (P : A.pointsOver L) (h : inChart (P.toMul.left ≫ f) j),
        ∀ k, φ (d k) = affineCoord (P.toMul.left ≫ f) j h k := by
    obtain ⟨y,hy,eq⟩ := n7AffineEvalRealize A.variety V ((affine_U K j).preimage f) φ
    refine ⟨Additive.ofMul y,hy,fun k => ?_⟩
    exact (DFunLike.congr_fun eq.symm (d k)).trans (Q484.AddGraph.chartEval f j y hy k)
  have backward (P : A.pointsOver L) (h : inChart (P.toMul.left ≫ f) j) :
      ∃ φ : Γ(A.variety.left,V) →ₐ[K] L,
        ∀ k, φ (d k) = affineCoord (P.toMul.left ≫ f) j h k :=
    ⟨ambientEval V P.toMul h,fun k => Q484.AddGraph.chartEval f j P.toMul h k⟩
  refine ⟨Q484.AddGraph.chartGen A.variety f hproj j,forward,backward,?_⟩
  ext v
  constructor
  · rintro ⟨P,h,hv⟩
    obtain ⟨φ,hφ⟩ := backward P h
    exact ⟨φ,funext fun k => (hφ k).trans (hv k).symm⟩
  · rintro ⟨φ,rfl⟩
    exact forward φ

#print axioms n7ChartPointRealization
end Q484.PackSeven
