import Q484.HeightFull.VectorOriginEval
import Q484.HeightFull.VectorAverageCorrection

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem vectorOriginTransition {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (deg : E.degree = 1)
    {U V W : Over (Spec (.of K))} (a : W ⟶ U) (b : W ⟶ V)
    (t : schemePoints E.total U) (r : schemePoints E.total V)
    (D : Fin E.degree → Γ(W.left, ⊤)) (v : Fin E.degree → Γ(U.left, ⊤))
    (g : Fin E.degree → Γ(V.left, ⊤)) (c : Fin E.degree → K) (u : Γ(V.left, ⊤))
    (hD : restrictPoints E.total a t - restrictPoints E.total b r = E.kernel W D)
    (h : ∀ i, (D i - a.left.appTop (v i) - b.left.appTop (g i)) * b.left.appTop u =
        baseConstant W (c i)) (hc : c ≠ 0)
    (p : ℂ → ℂ) (op : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p (-z) = -p z)
    (y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ V))
    (reg : ∀ f, AnalyticAt ℂ (fun z => ev (y z) f) 0)
    (s₀ r₀ s₁ r₁ : ℂ → E.ambientPoints ℂ)
    (lift : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ x : Over.mk (fieldSpecMap K ℂ) ⟶ W,
      x ≫ b = y z ∧ ev (y z) u = p z ∧
      restrictPoints E.total (x ≫ a) (t - E.kernel U v) = s₀ z ∧
      restrictPoints E.total (x ≫ b) r = r₀ z)
    (sa : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ X, E.project _ X = 0 ∧
      s₁ z = s₀ z - X ∧ X + X = s₀ z + s₀ (-z))
    (rb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ X, E.project _ X = 0 ∧
      r₁ z = r₀ z - X ∧ X + X = r₀ z + r₀ (-z)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      s₁ z - r₁ z = vectorPairMap E (algebraMap K ℂ) c (f z + 1 / p z) := by
  obtain ⟨inj,_,kernel,d,hn,_,_⟩ := vectorPairScale E (algebraMap K ℂ) c deg hc
  refine vectorAverageCorrection _ inj s₀ r₀ s₁ r₁ p
    (fun z => ev (y z) (g d) / algebraMap K ℂ (c d)) (reg (g d)).div_const ?_ op ?_ ?_
  · filter_upwards [lift] with z hz
    obtain ⟨x,xy,xu,xt,xr⟩ := hz
    have he := vectorOriginEval E deg a b t r D v g c u hD h d hn x
    rw [xt,xr,xy,xu] at he
    exact he
  · filter_upwards [sa] with z hz
    obtain ⟨X,hX,he,hs⟩ := hz
    obtain ⟨k,rfl⟩ := kernel X hX
    exact ⟨k,he,hs⟩
  · filter_upwards [rb] with z hz
    obtain ⟨X,hX,he,hs⟩ := hz
    obtain ⟨k,rfl⟩ := kernel X hX
    exact ⟨k,he,hs⟩

#print axioms vectorOriginTransition
end Q484.HeightFull
