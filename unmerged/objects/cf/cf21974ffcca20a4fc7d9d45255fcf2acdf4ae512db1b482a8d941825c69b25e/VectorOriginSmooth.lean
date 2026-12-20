import Q484.HeightFull.VectorOriginGerm
import Q484.AddSection.Eval

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Filter Topology
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency true

variable {K : Type} [Field K] [Algebra K ℂ] {V : Over (Spec (.of K))}
  (x : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ V)) (s w k : Γ(V.left, ⊤))

theorem vectorOriginSmooth
    (gen : Algebra.adjoin K ({s,w,k} : Set Γ(V.left, ⊤)) = ⊤)
    (hs : AnalyticAt ℂ (fun z => ev (x z) s) 0)
    (hw : AnalyticAt ℂ (fun z => ev (x z) w) 0)
    (hk : AnalyticAt ℂ (fun z => ev (x z) k) 0)
    (g : Γ(V.left, ⊤)) : AnalyticAt ℂ (fun z => ev (x z) g) 0 :=
  vectorOriginGerm s w k (fun z => ev (x z)) hs hw hk g (by rw [gen]; trivial)

theorem vectorOriginSmoothOverlap {W : Over (Spec (.of K))} (b : W ⟶ V)
    (y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ W))
    (agree : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x z = y z ≫ b)
    (gen : Algebra.adjoin K ({s,w,k} : Set Γ(V.left, ⊤)) = ⊤)
    (hs : AnalyticAt ℂ (fun z => ev (x z) s) 0)
    (hw : AnalyticAt ℂ (fun z => ev (x z) w) 0)
    (hk : AnalyticAt ℂ (fun z => ev (x z) k) 0)
    {n : ℕ} (g : Fin n → Γ(V.left, ⊤)) (c : Fin n → K) (d : Fin n)
    (hn : algebraMap K ℂ (c d) ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      f z = ev (y z ≫ b) (g d) / algebraMap K ℂ (c d) := by
  refine ⟨fun z => ev (x z) (g d) / algebraMap K ℂ (c d),
    (vectorOriginSmooth x s w k gen hs hw hk (g d)).div analyticAt_const hn, ?_⟩
  filter_upwards [agree] with z hz
  rw [hz]

#print axioms vectorOriginSmooth
#print axioms vectorOriginSmoothOverlap
end Q484.HeightFull
