import Q484.SingleCrystal.ChainNodeBounds

namespace Q484.Height
open Q484.Local Q484.AddChange NumberField Finset Q484.JointCrystal Q484.Crystal
open MarkedProjection ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I : Type} [Fintype I] [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "Lab" => Labels (upperMarks (I := I))

/-- The four price bounds are fixed before choosing the field, level, places or sample size. -/
theorem chainNodeMerge (Ca Cr Caway C₁ C₀ : ℝ)
    (ha : 0 ≤ Ca) (hr : 0 ≤ Cr) (hw : 0 ≤ Caway) (h₁ : 0 ≤ C₁) (h₀ : 0 ≤ C₀) :
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ {K : Type} [Field K] [NumberField K] {N : ℕ} [NeZero N]
      (f : Col I (PairIndex I) ≃ Fin d) (q awayCount : ℕ) (x : ℝ)
      (recv : Finset (FinitePlace K))
      (coord : (Fin d → ZMod N) → Unit × MarkedProjection.P Lab → K)
      (b₀ : FinitePlace K → ℝ),
    (∃ accept : ↥recv → (Fin d → ZMod N) → Prop,
      (∀ v y, (univ.filter fun a => ¬ accept v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤
        Fintype.card ((CurveBoxBlock I) → (Fin 2 → ZMod N))) ∧
      (∀ v, 0 ≤ b₀ v) ∧ (∀ st, coefficientCost st b₀ (fun _ => 0) ≤ Cr) ∧
      ∀ (v : ↥recv) y, accept v y → ∀ i, v.val (coord y i) ≤ Real.exp (b₀ v.val)) →
    (∃ arch : InfinitePlace K → (Fin d → ZMod N) → Prop,
      (∀ v y, (univ.filter fun a => ¬ arch v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤
        Fintype.card ((CurveBoxBlock I) → (Fin 2 → ZMod N))) ∧
      ∀ v y, arch v y → ∀ i, ‖v.embedding (coord y i)‖ ≤ Real.exp (Ca*(1+Real.log N))) →
    (∀ y, jointEnvelope (fun z => ∃ i, coord y i = z)
      (C₁*(1+Real.log N)+C₀*(1+Real.log N))) →
    (∃ b₁ : FinitePlace K → ℝ, (∀ v, 0 ≤ b₁ v) ∧
      (∀ st, coefficientCost st b₁ (fun _ => 0) ≤ Caway*(1+Real.log N)) ∧
      ∃ bad : FinitePlace K → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N),
        (∀ v r, ∑ b, (bad v b r).card ≤ awayCount) ∧
        ∀ v ∉ recv, ∀ y, curveBoxChartKeep f.symm (bad v) y → ∀ i,
          v (coord y i) ≤ Real.exp (b₁ v)) →
    ChainNodeBounds f q awayCount x Csample recv coord := by
  let C := max (max Ca (Cr+Caway)) (C₁+C₀)
  have ac : Ca ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have fc : Cr+Caway ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have rc : C₁+C₀ ≤ C := le_max_right _ _
  have hc := ha.trans ac
  refine ⟨C,hc,?_⟩
  intro K _ _ N _ f q awayCount x recv coord b₀ receive infinite row outside
  obtain ⟨accept,hacc,hb₀,cost₀,hrecv⟩ := receive
  obtain ⟨arch,harch,archBound⟩ := infinite
  obtain ⟨b₁,hb₁,cost₁,bad,cut,away⟩ := outside
  refine ⟨_,Cr,_,_,accept,arch,bad,b₀,b₁,hacc,harch,row,archBound,
    fun v _ r => cut v r,cost₀,cost₁,hrecv,away,hb₀,hb₁,?_⟩
  intro maxCost
  have hn := Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast NeZero.pos N)
  have hl : 0 ≤ 1+Real.log N := by positivity
  have bound : C*(1+Real.log N) ≤ maxCost :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) hc
  refine ⟨mul_nonneg ha hl,(mul_le_mul_of_nonneg_right ac hl).trans bound,?_,
    add_nonneg (mul_nonneg h₁ hl) (mul_nonneg h₀ hl),?_⟩
  · have h := (mul_le_mul_of_nonneg_right fc hl).trans bound
    linarith [mul_nonneg hr hn]
  · rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right rc hl).trans bound
#print axioms chainNodeMerge
end Q484.Height
