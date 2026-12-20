import Q484.Main.ReceivingTranslation
import Q484.Main.ReceivingBound

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

variable {I K L : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    [NontriviallyNormedField L] [Algebra K L] (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] {d : ℕ}
open Q484.Division Q484.Readout
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra Ω L] [IsScalarTower K Ω L]
open MvPolynomial
theorem fixedMarkedReceivingDisk [NumberField K] (cor : corpetModel) (alg : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I)
    (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (R : E.points) (dense : ∀ a : ℕ, 0 < a → DenseRange (fun m : ℤ => pointSupport A.variety
      (m • E.project (fieldSource K) (a • R)).toMul))
    (poly : MvPolynomial (Fin d) ℚ) (hpoly : poly ≠ 0) (hz : aeval (log R) poly = 0)
    (exp : (Fin d → L) → E.ambientPoints L)
    (he : ContinuousAt exp 0) (h0 : exp 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), exp (z.1 + z.2) = exp z.1 + exp z.2)
    (hder : HasFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ exp) 0) :
    ∃ (c : ℝ) (P : E.points) (g : MvPolynomial (Fin d) ℚ), 0 < c ∧
      DenseRange (fun m : ℤ => pointSupport A.variety
        (m • E.project (fieldSource K) P).toMul) ∧
      g ≠ 0 ∧ aeval (log P) g = 0 ∧
      exp (log P) = restrictPoints E.total (fieldPointArrow K L) P ∧
      ∀ {N : ℕ} (hM : A.MilneFiniteFlat) (hN : 0 < N) (prime : ¬ p ∣ N)
    (D : IntermediateField K Ω) (Q₀ : fieldRows E.total Ω) (hd : D = levelField N Q₀)
    (Q : fieldRows E.total D)
    (label : (Fin d → ZMod N) →+ fieldRows E.total D)
    (hQ : N • towerPoints K D Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) P)
    (hi : Function.Injective label)
    (ho : ∀ a : fieldRows E.total D, N • a = 0 → ∃ x, label x = a)
    (σ : D →ₐ[K] L),
      ∀ (j : ℕ) (Y : E.ambientPoints L),
        N • Y = j • restrictPoints E.total (fieldPointArrow K L) P →
        ∃! x, Y = receivingPoints E σ (label x) + exp (((j : L) / (N : L)) • log P) ∧
          (inChart ((projectAmbient E L (receivingPoints E σ (label x))).toMul.left ≫ f) i →
            separatedAt E f i c (receivingPoints E σ (label x)) ∧ separatedAt E f i c Y) := by
  obtain ⟨c,r,hc,hr,disk⟩ := uniform_receiving_disk E f p cor alg hf i exp he h0
  obtain ⟨P,g,hden,hg,hzero,heq,hw,hs⟩ :=
    small_mark E p C good log hn R dense poly hpoly hz exp he h0 ha hder han
      (Metric.closedBall 0 r) (Metric.closedBall_mem_nhds _ hr)
  have hv : ‖log P‖ ≤ r := by
    simpa [Metric.mem_closedBall] using hw 1 (by simp)
  refine ⟨c,P,g,hc,hden,hg,hzero,heq,?_⟩
  intro N hM hN prime D Q₀ hd Q label hQ hi ho σ j Y hY
  obtain ⟨_,_,_,rows⟩ := receiving_translation E hM hN P (log P) exp (hs N prime).1
    (hs N prime).2 D Q₀ hd Q label hQ hi ho σ
  obtain ⟨x,hx,uniq⟩ := rows j Y hY
  refine ⟨x,⟨hx,?_⟩,fun y hy => uniq y hy.1⟩
  intro hchart
  have ht : N • receivingPoints E σ (label x) = 0 := by
    rw [← map_nsmul, kummer_label_torsion, map_zero]
  obtain ⟨hT,hrow⟩ := disk (log P) hv N hN prime _ ht hchart
  exact ⟨hT,hx.symm ▸ hrow j⟩

end
end Q484.Main
