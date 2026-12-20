import Q484.HeightFull.RankAnalyticLift
namespace Q484.Height
open Filter Topology
open scoped Classical

private theorem clopenConeRatio {G F : Type} [NormedField F] [IsUltrametricDist F]
    [TopologicalSpace G] (X Y Z : G → F)
    (h : ‹TopologicalSpace G› = rankConeTopology X Y Z)
    (nz : ∀ a, Y a = 0 → Z a ≠ 0) (r : ℝ) (hr : 0 < r) :
    IsClopen {a | ‖Z a‖ ≤ r * ‖Y a‖} := by
  constructor
  · apply isOpen_compl_iff.mp
    rw [h]
    let v := fun a : G × Fˣ =>
      ((a.2 : F) * X a.1, (a.2 : F) * Y a.1, (a.2 : F) * Z a.1)
    letI : TopologicalSpace (G × Fˣ) := TopologicalSpace.induced v inferInstance
    have cv : Continuous v := continuous_induced_dom
    change IsOpen {a : G × Fˣ | ‖Z a.1‖ ≤ r * ‖Y a.1‖}ᶜ
    refine IsClosed.isOpen_compl ?_
    convert isClosed_le cv.snd.snd.norm (continuous_const.mul cv.snd.fst.norm :
      Continuous (fun a => r * ‖(a.2 : F) * Y a.1‖)) using 1
    ext a
    change ‖Z a.1‖ ≤ r * ‖Y a.1‖ ↔ ‖(a.2 : F) * Z a.1‖ ≤ r * ‖(a.2 : F) * Y a.1‖
    rw [norm_mul, norm_mul, mul_left_comm r, mul_le_mul_iff_right₀ (norm_pos_iff.mpr a.2.ne_zero)]
  · apply isOpen_iff_mem_nhds.mpr
    intro a ha
    change ‖Z a‖ ≤ r * ‖Y a‖ at ha
    have ne : Y a ≠ 0 := by
      intro hz
      rw [hz,norm_zero,mul_zero] at ha
      exact (norm_pos_iff.mpr (nz a hz)).not_ge ha
    obtain ⟨hn,_,hc⟩ := rankConeChart X Y Z h a ne
    have eq (b : G) (hb : Y b ≠ 0) :
        Z b / Y b ∈ Metric.closedBall (0 : F) r ↔ ‖Z b‖ ≤ r * ‖Y b‖ := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_div, div_le_iff₀ (norm_pos_iff.mpr hb)]
    have op := IsUltrametricDist.isOpen_closedBall (0 : F) hr.ne'
    filter_upwards [hn, hc.preimage_mem_nhds (op.mem_nhds ((eq a ne).mpr ha))] with b hb hm
    exact (eq b hb).mp hm

local instance rankStandardPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

theorem rankStandardTopology (W : WeierstrassCurve.Affine ℤ) (q : Nat.Primes)
    [T : TopologicalSpace (bernardiFibre W q)] [IsTopologicalAddGroup (bernardiFibre W q)]
    (h : T = rankProjectiveTopology W q) :
    TotallySeparatedSpace (bernardiFibre W q) := by
  let Y := fun A : bernardiFibre W q => if A = 0 then (1 : ℚ_[q.val]) else bernardiActualY W q.val A
  let Z := fun A : bernardiFibre W q => if A = 0 then (0 : ℚ_[q.val]) else 1
  have nz : ∀ a, Y a = 0 → Z a ≠ 0 := by
    intro a
    by_cases e : a = 0 <;> simp [Y,Z,e]
  constructor
  intro a _ b _ hab
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let r := (‖Y (b-a)‖ + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hc := (clopenConeRatio (bernardiActualX W q.val) Y Z h nz r hr).preimage
    (continuous_id.sub (continuous_const (y := a)))
  let s := {z : bernardiFibre W q | ‖Z (z-a)‖ ≤ r * ‖Y (z-a)‖}
  have cs : IsClopen s := hc
  have ha : a ∈ s := by simp [s,Z,Y,hr.le]
  have hb : b ∈ sᶜ := by
    change ¬ ‖Z (b-a)‖ ≤ r * ‖Y (b-a)‖
    rw [show Z (b-a) = 1 by simp [Z,hba], norm_one,not_le]
    unfold r
    rw [inv_mul_lt_iff₀ (by positivity), mul_one]
    exact lt_add_one _
  exact ⟨s,sᶜ,cs.isOpen,cs.isClosed.isOpen_compl,ha,hb,by simp,disjoint_compl_right⟩

#print axioms rankStandardTopology
end Q484.Height



