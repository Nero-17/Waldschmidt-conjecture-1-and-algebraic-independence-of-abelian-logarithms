import Q484.Main.GeneratorMark
import Q484.ReceivingFull.MixedLevel
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.AddGauss Q484.Readout Q484.Geometry Q484.Local Q484.Main
open Q484.Projection.ProjectiveChart Q484.TangentBase Q484.Arch Q484.Spread
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem mixed_disk (p : ℕ) [Fact p.Prime]
    {K I : Type} [Field K] [NumberField K] [Fintype I] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L] [IsAlgClosed L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (a : E.parameters (Fin n)) (hc : E.goodParameters a) (good : chartGood a)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord a ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord a ∘ e) 0)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ C.U)
    (haff : IsAffineOpen C.U) (gen : Function.Surjective (MvPolynomial.aeval (R := K) C.coord))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) :
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ x y : Fin n → L, ‖x‖ ≤ δ → ‖y‖ ≤ δ → e (x + y) = e x + e y) ∧
      jetControl E a good e C H δ ∧
    ∃ W ∈ 𝓝 (0 : Fin n → L), ∃ V ∈ 𝓝 (0 : L),
    ∀ {T : Type} (v : Fin n → L) (w : T → L),
      (∀ t : L, ‖t‖ ≤ 1 → t • v ∈ W) → (∀ i, w i ∈ V) →
      (∀ u, ‖Sum.elim v w u‖ ≤ δ/2) ∧
      ∀ (N : ℕ) [NeZero N], ¬ p ∣ N → ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord H (Y + e (t • v)) := by
  obtain ⟨H,r,hH,hr,series⟩ :=
    fixed_gauss p L E a hc e he he0 ha hd han f hf i C.U hV haff C.coord gen cor dense
  obtain ⟨δ,hδ,hle,add,ctrl⟩ :=
    jetControl_exists E a good e C H p hc he he0 ha hd han hexp haff gen hH
  refine ⟨H,δ,hH,hδ,hle,add,ctrl,Metric.ball 0 (min r (δ/2)),
    Metric.ball_mem_nhds _ (lt_min hr (by positivity)),Metric.ball 0 (δ/2),
    Metric.ball_mem_nhds _ (by positivity),?_⟩
  intro T v w small hw
  have hs (t : L) (ht : ‖t‖ ≤ 1) : ‖t • v‖ < min r (δ/2) := by
    simpa only [Metric.mem_ball,dist_zero_right] using small t ht
  constructor
  · have hv : ‖v‖ < min r (δ/2) := by simpa using hs 1 (by simp)
    rintro (j|j)
    · exact (norm_le_pi_norm v j).trans ((lt_min_iff.mp hv).2.le)
    · have h : ‖w j‖ < δ/2 := by simpa only [Metric.mem_ball,dist_zero_right] using hw j
      exact h.le
  intro N inst hp Y hY hi t ht
  have sm := (lt_min_iff.mp (hs t ht)).1.le
  obtain ⟨hm,hseries⟩ := series Y N (NeZero.pos N) hp hY hi
  refine ⟨hm _ sm,fun j => ?_⟩
  obtain ⟨b,hb,heq⟩ := hseries j
  obtain ⟨hsum,eq⟩ := heq _ sm
  rw [eq]
  exact gauss_eval b hr hH.le hb _ sm hsum

#print axioms mixed_disk
end Q484.ReceivingFull
