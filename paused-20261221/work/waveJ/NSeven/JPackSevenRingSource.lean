import JPackSevenRingData
import JPackSevenFiniteSource
open Q484.PackSeven

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def N7RingInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I),
      let S := {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
        (h : inChart (Q.toMul.left ≫ f) j),
        ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
      let D := integralChartIdeal S
      ∃ (ρ : valuationSubring p L), (ρ : L) ≠ 0 ∧ ‖(ρ : L)‖ < 1 ∧
        n7_ring_data M ρ ((Ideal.Quotient.mk D).comp MvPolynomial.C)
          (Ideal.Quotient.mk D (MvPolynomial.X i)) (fun k g =>
        ∀ (P : ℕ → A.pointsOver L),
        (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
        ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
        ∀ a : ℕ → I → valuationSubring p L,
        (∀ n k, (a n k : L) = affineCoord ((P n).toMul.left ≫ f) j (hj n) k) →
        ∀ hD : ∀ n, ∀ x ∈ D, MvPolynomial.aeval (a n) x = 0,
        Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty
          (fun l => ‖(chartEval (a n) D (hD n) (g l) : L)‖)) atTop (𝓝 0) →
          ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i)

theorem n7_finite_of_ring (model : N7RingInput) : N7FiniteChartInput := by
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  let r := fun (Q : A.pointsOver L) (v : I → valuationSubring p L) =>
    ∃ h : inChart (Q.toMul.left ≫ f) j,
      ∀ t, (v t : L) = affineCoord (Q.toMul.left ≫ f) j h t
  let S := {v : I → valuationSubring p L | ∃ Q, r Q v}
  let D := integralChartIdeal S
  have hu : ∀ Q a b, r Q a → r Q b → a = b := by
    rintro Q a b ⟨h,ha⟩ ⟨h',hb⟩
    funext t
    apply Subtype.ext
    exact (ha t).trans (hb t).symm
  obtain ⟨ρ,hρ,hsmall,ringdata⟩ := model p L dense K M A I f hproj i j
  obtain ⟨k,g,presentation⟩ := n7_ring_data.present ringdata
  obtain ⟨hg,hctrl⟩ := finite_chart_presentation.apply_flat presentation
  obtain ⟨d,hd⟩ := n7_extend_value r hu (fun Q v hv =>
    Finset.univ.sup' Finset.univ_nonempty (fun l =>
      ‖(chartEval v D (integralChartIdeal_eval (show v ∈ S from ⟨Q,hv⟩)) (g l) : L)‖))
  refine ⟨D,ρ,hρ,hsmall,fun _ hv => integralChartIdeal_eval hv,k+1,g,d,1,1,one_pos,hg,?_⟩
  intro P tors hj a ha he
  have heq (n : ℕ) : d (P n) = Finset.univ.sup' Finset.univ_nonempty
      (fun l => ‖(chartEval (a n) D (he n) (g l) : L)‖) :=
    hd (P n) (a n) ⟨hj n,ha n⟩
  have hspec (n : ℕ) := model_max_spec
    (fun l => ‖(chartEval (a n) D (he n) (g l) : L)‖)
    (fun _ => norm_nonneg _) (d (P n)) (heq n)
  refine ⟨fun n => (hspec n).1, fun n => (hspec n).2.1, fun n => (hspec n).2.2, ?_⟩
  intro hlim
  apply hctrl P tors hj a ha he
  exact hlim.congr' (Eventually.of_forall heq)

theorem n7_ring_for_n40 (model : N7RingInput) : corpetModel :=
  n7_model_for_n40 (n7_finite_of_ring model)

end Q484.Main
