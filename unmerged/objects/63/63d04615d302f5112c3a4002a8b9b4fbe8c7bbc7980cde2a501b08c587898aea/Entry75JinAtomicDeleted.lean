import Q484.JointCrystal.CurveBoxChartPoints
import Q484.HeightFull.ChosenGeneratorDeleteAll
import Q484.HeightFull.MarkedJetDeleted

namespace Q484.HeightGrid
open Q484.JointCrystal Q484.Height Q484.Crystal Q484.Smooth Q484.Scales Filter Finset
open scoped Classical
set_option maxHeartbeats 1500000

theorem entry75JinAtomicDeleted {I : Type} [LinearOrder I] [Fintype I]
    {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    let R := smoothR m
    ∀ [NeZero N] {G W U A A₀ : Type} [Fintype G] [DecidableEq G]
      [AddCommGroup A] [AddCommGroup A₀]
      (e : G ≃ (Fin d → ZMod N)) (shift : W → Equiv.Perm G)
      (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
      (β : killedBy N A ≃+ ZMod N × ZMod N) (Q P : I → A)
      (bad : W → U → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N)),
      (∀ v u b a, (bad v u b a).card ≤ C) →
      ∃ except : W → U → Finset G,
        (∀ v u y, y ∉ except v u →
          curveBoxPointKeep idx β₀ β Q P (e y) ∧
          curveBoxPointKeep idx β₀ β Q P (e (shift v y)) ∧
          curveBoxChartKeep idx (bad v u) (e y)) ∧
        ∀ J : ℕ,
        let deleted := Fintype.card (JetIndex d J) * (Fintype.card G / ⌊R⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R^31 ≤ Fintype.card (JetIndex d J × G) := by
  let count := Fintype.card (CurveBoxBlock I) * (2 * Fintype.card I + 1)
  let total := count + count + Fintype.card (CurveBoxBlock I) * C
  filter_upwards [chosenDeleteBudget total, smooth_top.eventually (eventually_ge_atTop (2^40))]
    with m hm hr
  intro k hk N R _ G W U A A₀ _ _ _ _ e shift β₀ β Q P bad hb
  obtain ⟨chart,hchart,hkeep⟩ := curveBoxChartBound idx (curveBoxFailures β₀ β Q P)
    (curveBoxFailures_card β₀ β Q P)
  choose localBad hlocal good using fun v u => curveBoxChartBound idx (bad v u) (hb v u)
  let except := fun v u => (chart.image e.symm ∪ chart.image ((shift v).trans e).symm) ∪
    (localBad v u).image e.symm
  refine ⟨except,?_,?_⟩
  · intro v u y hy
    have keep (x) (hx : x ∉ chart) :=
      (curveBoxPointKeep_iff idx β₀ β Q P x).mpr (hkeep x hx)
    refine ⟨keep _ (fun h => hy (mem_union.mpr (.inl (mem_union.mpr (.inl
      (mem_image.mpr ⟨e y,h,e.symm_apply_apply y⟩)))))),
      keep _ (fun h => hy (mem_union.mpr (.inl (mem_union.mpr (.inr
      (mem_image.mpr ⟨e (shift v y),h,((shift v).trans e).symm_apply_apply y⟩)))))),
      good v u _ (fun h => hy (mem_union.mpr (.inr (mem_image.mpr ⟨e y,h,e.symm_apply_apply y⟩))))⟩
  intro J deleted
  constructor
  · intro v u
    have card : (except v u).card ≤ chart.card + chart.card + (localBad v u).card :=
      (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le)
    have size : (except v u).card * N^2 ≤ total * Fintype.card G := by
      refine (Nat.mul_le_mul_right _ card).trans ?_
      rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card]
      unfold total count
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add hchart hchart) (hlocal v u)
    have hR : 1 ≤ R := by unfold R; linarith
    refine Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (pow_pos (Nat.floor_pos.mpr hR) 40)).mpr ?_)
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (NeZero.pos N) 2)
    rw [Nat.mul_assoc, Nat.mul_comm (⌊R⌋₊^40), ← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right _ size).trans ?_
    rw [Nat.mul_comm total, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.le_add_right total 4)).trans (hm k hk))
  · rw [Fintype.card_prod]
    exact Q484.ReceivingFull.chosen_deleted_alpha _ _ hr

#print axioms entry75JinAtomicDeleted
end Q484.HeightGrid

