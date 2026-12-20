import Q484.MixedFull.GridTorusUniform

open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartPhysical
open Q484.Mixed Q484.Geometry Q484.General Q484.Readout Q484.QuantTheta Q484.Local Q484.PositiveSection
open Q484.Smooth NumberField Module MvPolynomial
set_option maxHeartbeats 1800000

theorem markedTorusCosts {K T : Type} [Field K] [NumberField K] [Fintype T]
    {A : AbelianVariety K} {E : VectorExtension A} (R : E.points × Additive (T → Kˣ)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
    let x := (vectorMarked (L := F) E T R).2.toMul
    ∃ (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧ (∀ s, coefficientCost s f a ≤ H) ∧
      (∀ v, a v ≤ H) ∧
      (∀ (v : FinitePlace F) t, v (x t : F) ≤ Real.exp (f v) ∧ v ((x t : F)⁻¹) ≤ Real.exp (f v)) ∧
      (∀ (v : InfinitePlace F) t, ‖v.embedding (x t : F)‖ ≤ Real.exp (a v) ∧
        ‖v.embedding ((x t : F)⁻¹)‖ ≤ Real.exp (a v)) := by
  let W : Fin 2 → T → MvPolynomial T K := fun j i =>
    C (if j = 0 then (R.2.toMul i : K) else (R.2.toMul i : K)⁻¹)
  obtain ⟨H,hH,env⟩ := zeroJetBaseChange W
  let g := fun z : (K →+* ℂ) × T =>
    max ‖z.1 (R.2.toMul z.2 : K)‖ ‖z.1 ((R.2.toMul z.2 : K)⁻¹)‖
  obtain ⟨B,hB⟩ := (Set.finite_range g).bddAbove
  have hlog := Real.log_nonneg (le_max_left (1 : ℝ) B)
  refine ⟨H + Real.log (max 1 B),add_nonneg hH hlog,?_⟩
  intro F _ _ _ x
  obtain ⟨f,a,hf,ha,fin,_,cost⟩ := env F
  refine ⟨f,fun _ => Real.log (max 1 B),hf,fun _ => hlog,?_,fun _ => le_add_of_nonneg_left hH,?_,?_⟩
  · intro s
    unfold coefficientCost
    rw [← Finset.sum_mul, infinite_weight_normalized, one_mul]
    refine add_le_add (le_trans (le_add_of_nonneg_right ?_) (cost s)) le_rfl
    exact Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (ha v)
  · intro v t
    constructor
    · apply fin
      refine ⟨0,t,0,?_⟩
      change _ = algebraMap K F (R.2.toMul t : K)
      simp [W]
    · apply fin
      refine ⟨1,t,0,?_⟩
      change _ = (algebraMap K F (R.2.toMul t : K))⁻¹
      simp [W]
  · intro v t
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    let σ : K →+* ℂ := v.embedding.comp (algebraMap K F)
    have h := (hB (show g (σ,t) ∈ Set.range g from ⟨_,rfl⟩)).trans (le_max_right 1 B)
    change ‖v.embedding (algebraMap K F (R.2.toMul t : K))‖ ≤ _ ∧
      ‖v.embedding ((algebraMap K F (R.2.toMul t : K))⁻¹)‖ ≤ _
    rw [← map_inv₀ (algebraMap K F)]
    exact max_le_iff.mp h

#print axioms markedTorusCosts
end Q484.ChartPhysical
