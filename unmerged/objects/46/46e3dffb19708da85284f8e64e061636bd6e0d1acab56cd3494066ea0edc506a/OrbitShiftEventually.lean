import Q484.HeightFull.GoodMarkedSampleModel
import Q484.Main.SimultaneousGrid
import Q484.Division.Bounds
open NumberField Filter
open scoped Classical NumberField
namespace Q484.Height
open Q484.Main Q484.Division Q484.Local Q484.Readout Q484.Scales Q484.Crystal Q484.Geometry
set_option maxHeartbeats 3500000
variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K]
local notation "J" => (I ⊕ (Bool × Fin 2))

theorem orbitShiftEventually (place : Ideal (𝓞 K)) [place.IsMaximal]
    (d : ℕ) {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (extra : ℕ := 0) :
    ∃ c : ℕ, Fintype.card J + extra ≤ c ∧ ∀ᶠ m : ℕ in atTop,
      let N := m^k
      let p := ⌈smoothR m^31⌉₊
      let q := ⌊(N:ℝ)^δ⌋₊
      ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F] [IsScalarTower ℚ K F],
        (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^(k*(labelExponent I+2)+1) →
        NeZero p ∧ (smoothR m)^31 ≤ (p:ℝ) ∧ 0 < q ∧ c ≤ p^2 ∧
        3 * ((p^2).choose 2 * Fintype.card J) < N^2 ∧
        3 * ((p^2)*(p^2)) < Fintype.card (J → ZMod N × ZMod N) ∧
        3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
          Fintype.card (Fin d → ZMod N)) * (p^2).choose c) < q^c := by
  let r := k*(labelExponent I+2)+1
  let n := d+r+Fintype.card J+extra
  obtain ⟨c,hc,ev⟩ := simultaneous_grid place n 1 hk hδ hδ'
  rw [Fintype.card_option,Fintype.card_fin,mul_one] at hc
  have hj : Fintype.card J + extra ≤ c := by unfold n at hc; omega
  refine ⟨c,hj,?_⟩
  filter_upwards [ev 1 1] with m hm
  intro N p q _ F _ _ _ _ hfield
  obtain ⟨hq,hs,hi,hpop,_,hcount⟩ := hm
  have hp : NeZero p := by
    constructor
    intro h
    change c ≤ p^2 at hs
    rw [h] at hs
    simp at hs
    omega
  have hf : Module.finrank ℚ F ≤ m^r := by
    exact_mod_cast (le_add_of_nonneg_right (Q484.Division.rootDiscr_nonneg F)).trans hfield
  have hN : m ≤ N := Nat.le_self_pow hk.ne' m
  have hn : Module.finrank K F ≤ N^(n^2+n+1) := by
    have hf' : Module.finrank K F ≤ Module.finrank ℚ F := by
      rw [← Module.finrank_mul_finrank ℚ K F]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    refine hf'.trans (hf.trans ((Nat.pow_le_pow_left hN r).trans ?_))
    exact Nat.pow_le_pow_right (NeZero.pos N) (by unfold n; omega)
  refine ⟨hp,Nat.le_ceil _,hq,hs,?_,hpop.trans_le ?_,?_⟩
  · rw [Fintype.card_option,Fintype.card_fin,mul_one] at hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _
      (show Fintype.card J ≤ n+1 by unfold n; omega))) hi
  · rw [Fintype.card_fun,Fintype.card_prod,ZMod.card]
    exact (Nat.le_mul_of_pos_right _ (NeZero.pos N)).trans (Nat.le_self_pow
      (by simp [Fintype.card_sum]) _)
  · have hg : Fintype.card (Fin d → ZMod N) ≤ Fintype.card (FullGrid (Fin n) N) := by
      rw [Fintype.card_congr (fullGridEquiv (Fin n) N)]
      simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Letter,Fintype.card_sum,
        Fintype.card_unit,Fintype.card_prod]
      apply Nat.pow_le_pow_right (NeZero.pos N)
      unfold n
      nlinarith
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ hg))) (hcount hn)

#print axioms orbitShiftEventually
end Q484.Height

