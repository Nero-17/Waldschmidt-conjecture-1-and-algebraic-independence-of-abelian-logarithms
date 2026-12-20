import Q484.HeightComplex.FrameManyGrid
import Q484.FourierCut.CoordinateBall
import Q484.FourierCut.Polynomial

namespace Q484.Height.MarkedProjection
open Q484.FourierCut Filter Topology
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {I : Type} {K : I → Type} {d : ℕ}

def FrameForms.manySafe (A : FrameForms K d) (E : I → EllipticChart K) (p : Fin d → ℂ) : Prop :=
  (∀ i, (E i).S (A.z i p) ≠ 0) ∧ (∀ i j, (E i).S (A.z i p + (E i).q i j) ≠ 0) ∧
  (∀ i j, (E i).X (A.z i p) - (E i).X ((E i).q i j) ≠ 0)

theorem FrameForms.manyAnalytic (A : FrameForms K d) (E : I → EllipticChart K)
    (p : Fin d → ℂ) (h : A.manySafe E p) (j : Unit × P K) :
    AnalyticAt ℂ (fun u => A.manyChart E u j) p := by
  have lin (f : (Fin d → ℂ) →ₗ[ℂ] ℂ) : AnalyticAt ℂ f p :=
    (show (Fin d → ℂ) →L[ℂ] ℂ from ⟨f, f.continuous_of_finiteDimensional⟩).analyticAt p
  have hreg (i : I) (f : ℂ → ℂ) (hd : ∀ z, (E i).S z ≠ 0 → DifferentiableAt ℂ f z) :
      AnalyticAt ℂ (fun u => f (A.z i u)) p := by
    have hv : DifferentiableOn ℂ f {z | (E i).S z ≠ 0} :=
      fun z hz => (hd z hz).differentiableWithinAt
    have hn : {z | (E i).S z ≠ 0} ∈ 𝓝 (A.z i p) :=
      (E i).hd.continuous.continuousAt.eventually_ne (h.1 i)
    exact (hv.analyticAt hn).comp (lin (A.z i))
  have hx (i : I) := hreg i (E i).X (fun z hz => ((E i).hX z hz).differentiableAt)
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · exact analyticAt_const
  · exact lin A.x
  · fin_cases r
    · exact (lin (A.t i)).sub (hreg i (E i).ζ (fun z hz => ((E i).hζ z hz).differentiableAt))
    · exact hx i
    · exact hreg i (E i).Y (fun z hz => ((E i).hY z hz).differentiableAt)
  · have hz := lin (A.z i)
    have hn : AnalyticAt ℂ (fun u => (E i).S (A.z i u + (E i).q i j)) p :=
      ((E i).hd.analyticAt _).comp (hz.add analyticAt_const)
    have hb : AnalyticAt ℂ (fun u => (E i).S (A.z i u) * (E i).S ((E i).q i j)) p :=
      (((E i).hd.analyticAt _).comp hz).mul analyticAt_const
    have hy : AnalyticAt ℂ (fun u => (A.manyValues E u).Y i j) p := by
      change AnalyticAt ℂ (fun u => Complex.exp (A.γ i j u) *
        ((E i).s i j * (E i).S (A.z i u + (E i).q i j) / ((E i).S (A.z i u) * (E i).S ((E i).q i j)) *
          Complex.exp (-(A.t i u * (E i).q i j)))) p
      simp only [div_eq_mul_inv]
      exact (lin (A.γ i j)).cexp.mul
        (((analyticAt_const.mul hn).mul (hb.inv (mul_ne_zero (h.1 i) ((E i).hq i j)))).mul
          ((lin (A.t i)).mul analyticAt_const).neg.cexp)
    have hny : (A.manyValues E p).Y i j ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
        (div_ne_zero (mul_ne_zero ((E i).hs i j) (h.2.1 i j)) (mul_ne_zero (h.1 i) ((E i).hq i j)))
        (Complex.exp_ne_zero _))
    have ha : AnalyticAt ℂ (fun u => (E i).X (A.z i u) - (E i).X ((E i).q i j)) p :=
      (hx i).sub analyticAt_const
    fin_cases r
    · exact ha.inv (h.2.2 i j)
    · exact hy
    · exact hy.inv hny

theorem FrameForms.manyUniformBalls [Fintype I] [∀ i, Fintype (K i)]
    (A : FrameForms K d) (E : I → EllipticChart K) {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hη : 0 < η)
    (hs : ∀ x ∈ Ω, A.manySafe E (fun j => (x j : ℂ))) :
    ∃ ρ W : ℝ, 0 < ρ ∧ 1 ≤ W ∧ generatorBalls (A.manyChart E) Ω η ρ W :=
  uniformCoordinateBall hΩ hη (A.manyChart E) (fun x hx => A.manyAnalytic E _ (hs x hx))

def Values.bounded (a : Values (F := ℂ) K) (W : ℝ) : Prop :=
  ‖a.X‖ ≤ W ∧ (∀ i, ‖a.B i‖ ≤ W ∧ ‖a.W i‖ ≤ W ∧ ‖a.W' i‖ ≤ W) ∧
  (∀ i j, ‖(a.W i - a.U i j)⁻¹‖ ≤ W ∧ ‖a.Y i j‖ ≤ W ∧ ‖(a.Y i j)⁻¹‖ ≤ W)

theorem FrameForms.balls (A : FrameForms K d) (E : I → EllipticChart K)
    {Ω : Set (Fin d → ℝ)} {η ρ W : ℝ} (hW : 1 ≤ W)
    (hs : ∀ x, η < Metric.infDist x Ωᶜ →
      ∀ p ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, A.manySafe E p ∧ (A.manyValues E p).bounded W) :
    generatorBalls (A.manyChart E) Ω η ρ W := by
  intro x hx
  refine ⟨fun j p hp => A.manyAnalytic E p (hs x hx p hp).1 j, ?_⟩
  intro p hp j
  have h := (hs x hx p hp).2
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simpa only [FrameForms.chart, affine, norm_one] using hW
  · exact h.1
  · fin_cases r
    · exact (h.2.1 i).1
    · exact (h.2.1 i).2.1
    · exact (h.2.1 i).2.2
  · fin_cases r
    · exact (h.2.2 i j).1
    · exact (h.2.2 i j).2.1
    · exact (h.2.2 i j).2.2


#print axioms FrameForms.manyUniformBalls
end Q484.Height.MarkedProjection
