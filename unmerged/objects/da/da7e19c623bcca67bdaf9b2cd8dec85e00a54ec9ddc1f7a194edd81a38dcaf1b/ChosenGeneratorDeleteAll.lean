import Q484.HeightFull.ChosenGeneratorDelete
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Scales Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {I B : Type} [LinearOrder I] [Fintype I] [AddCommGroup B]
    {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "T" => I ⊕ (Fin 2 ⊕ Fin 2)

open Q484.Height.MarkedProjection

theorem chosenDeleteBudget (r : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      (r+4) * ⌊smoothR m⌋₊^40 ≤ (m^k)^2 := by
  filter_upwards [eventually_ge_atTop (r+4),chartWeight (p:=1) (v:=154) le_rfl le_rfl,
    smooth_top.eventually (eventually_ge_atTop 1)] with m hm hw hr
  intro k hk
  have h : ⌊smoothR m⌋₊^40 ≤ m := by
    have hh : (⌊smoothR m⌋₊:ℝ)^40 ≤ (m:ℝ) :=
      (pow_le_pow_left₀ (by positivity) (Nat.floor_le (smoothR_pos m).le) 40).trans
        ((pow_le_pow_right₀ hr (by decide : 40 ≤ 154)).trans (by simpa using hw.2.1))
    exact_mod_cast hh
  have hmk : m ≤ m^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ m by omega) hk
  rw [pow_two]
  exact Nat.mul_le_mul (hm.trans hmk) (h.trans hmk)

theorem chosenGeneratorDeleteAll (e : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
      ∀ {Y : Type} [AddCommGroup Y] (β : killedBy (m^k) Y ≃+ ZMod (m^k) × ZMod (m^k))
      (π : Equiv.Perm (Multiplicative (Fin d → ZMod (m^k)))),
    ∃ chart : Finset (Multiplicative (Fin d → ZMod (m^k))),
      chart.card * (m^k)^2 ≤ (Fintype.card I+4)*Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      chart.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      ∀ x ∉ chart, ∀ i, chosenGeneratorBase β ((π x).toAdd ∘ e.symm) i ≠ 0 := by
  filter_upwards [chosenDeleteBudget (Fintype.card I)] with m hm
  intro k hk nz Y _ β π
  obtain ⟨chart,ht,hx⟩ := chosenGeneratorDelete e β π Finset.univ
  rw [Finset.card_univ,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin] at ht
  refine ⟨chart,ht,?_,fun x h i => hx x h i (Finset.mem_univ _)⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card I + 4 by omega)
  rw [← mul_assoc,mul_comm (Fintype.card I + 4),mul_assoc]
  exact (Nat.mul_le_mul_left _ (hm k hk)).trans ht
#print axioms chosenGeneratorDeleteAll
end
end Q484.HeightGrid
