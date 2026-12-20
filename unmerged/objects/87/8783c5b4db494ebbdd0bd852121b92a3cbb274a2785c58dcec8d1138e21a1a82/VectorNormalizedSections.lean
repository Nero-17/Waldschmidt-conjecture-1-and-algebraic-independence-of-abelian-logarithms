import Q484.HeightFull.VectorOriginTransition
import Q484.HeightFull.VectorOpenAdjust
import Q484.HeightFull.VectorOriginLift
import Q484.HeightFull.VectorOddGerm
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
noncomputable def vectorLocalValue (s : ∀ k, standardObject A e k ⟶ E.total)
    (k : Fin 3) (y : A.pointsOver ℂ) : E.ambientPoints ℂ :=
  if h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K k then sectionValueAt E e s k y h else 0


theorem vectorNormalizedSections (deg : E.degree = 1)
    {V W : Over (Spec (.of K))} (a : W ⟶ (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))) (b : W ⟶ V)
    (i : (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) ⟶ standardObject A e 2) [IsIso i] (j : V ⟶ standardObject A e 1)
    (s : ∀ k, standardObject A e k ⟶ E.total)
    (hs : ∀ k, s k ≫ E.projection = standardMap A e k)
    (j₁ : standardObject A e 1 ⟶ standardObject A e 1)
    (j₂ : standardObject A e 2 ⟶ standardObject A e 2)
    (h₁ : j₁ ≫ standardMap A e 1 = (standardMap A e 1)⁻¹)
    (h₂ : j₂ ≫ standardMap A e 2 = (standardMap A e 2)⁻¹)
    (D : Fin E.degree → Γ(W.left, ⊤)) (v : Fin E.degree → Γ((vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))).left, ⊤))
    (g : Fin E.degree → Γ(V.left, ⊤)) (c : Fin E.degree → K) (u : Γ(V.left, ⊤))
    (hD : restrictPoints E.total a (Additive.ofMul (i ≫ s 2)) -
      restrictPoints E.total b (Additive.ofMul (j ≫ s 1)) = E.kernel W D)
    (h : ∀ d, (D d - a.left.appTop (v d) - b.left.appTop (g d)) * b.left.appTop u =
        baseConstant W (c d)) (hc : c ≠ 0)
    (l : ℂ →+ A.pointsOver ℂ) (p : ℂ → ℂ) (op : ∀ᶠ (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) in 𝓝[≠] (0 : ℂ), p (-(vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))) = -p (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))))
    (y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ V))
    (reg : ∀ f, AnalyticAt ℂ (fun (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) => ev (y (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))) f) 0)
    (lift : ∀ᶠ (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) in 𝓝[≠] (0 : ℂ), ∃ x : Over.mk (fieldSpecMap K ℂ) ⟶ W,
      x ≫ b = y (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) ∧ ev (y (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))) u = p (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) ∧
      x ≫ a ≫ i ≫ standardMap A e 2 = (l (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))).toMul ∧
      x ≫ b ≫ j ≫ standardMap A e 1 = (l (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))).toMul) :
    ∃ t : ∀ k, standardObject A e k ⟶ E.total,
      (∀ k, t k ≫ E.projection = standardMap A e k) ∧
      j₁ ≫ t 1 = (t 1)⁻¹ ∧ j₂ ≫ t 2 = (t 2)⁻¹ ∧
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) in 𝓝[≠] (0 : ℂ),
        vectorLocalValue E e t 2 (l (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))) - vectorLocalValue E e t 1 (l (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))) =
        vectorPairMap E (algebraMap K ℂ) c (f (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) + 1 / p (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))) := by
  obtain ⟨q,hq,q₁,q₂,_⟩ := vectorOpenAdjust E e s hs i v
  obtain ⟨t,ht,_,o₁,o₂⟩ := vectorOddPair E e q hq j₁ j₂ h₁ h₂
  refine ⟨t,ht,o₁.1,o₂.1,?_⟩
  let value := fun (r : ∀ k, standardObject A e k ⟶ E.total) k (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) => vectorLocalValue E e r k (l (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))))
  refine vectorOriginTransition E deg a b _ _ D v g c u hD h hc p op y reg
    (value q 2) (value q 1) (value t 2) (value t 1) ?_
    (vectorOddGermKernel E e 2 j₂ h₂ q t o₂ l _ _ ?_)
    (vectorOddGermKernel E e 1 j₁ h₁ q t o₁ l _ _ ?_)
  · filter_upwards [lift] with (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) hz
    obtain ⟨x,xy,xu,xa,xb⟩ := hz
    obtain ⟨hy,hr,hv,hw⟩ := vectorOriginLift E e q a b i j x (l (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))) xa xb
    rw [q₂] at hv
    rw [q₁] at hw
    exact ⟨x,xy,xu,hv.trans (dif_pos hy).symm,hw.trans (dif_pos hr).symm⟩
  · filter_upwards [lift] with (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) hz
    obtain ⟨x,_,_,xa,xb⟩ := hz
    obtain ⟨hy,_,_,_⟩ := vectorOriginLift E e q a b i j x (l (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))) xa xb
    exact ⟨hy,dif_pos hy,dif_pos hy⟩
  · filter_upwards [lift] with (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3))) hz
    obtain ⟨x,_,_,xa,xb⟩ := hz
    obtain ⟨_,hr,_,_⟩ := vectorOriginLift E e q a b i j x (l (vectorOpen A (e ⁻¹ᵁ U K (2 : Fin 3)))) xa xb
    exact ⟨hr,dif_pos hr,dif_pos hr⟩
#print axioms vectorNormalizedSections
end Q484.HeightFull

