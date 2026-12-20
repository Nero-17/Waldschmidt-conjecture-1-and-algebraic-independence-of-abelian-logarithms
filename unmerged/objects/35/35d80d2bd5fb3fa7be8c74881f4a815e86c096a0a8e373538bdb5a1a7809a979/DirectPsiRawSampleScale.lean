import Q484.Main.WordFieldSize
import Q484.Main.SimultaneousGrid

open NumberField Filter
open scoped Classical NumberField
namespace Q484.Signed.Direct
open Q484.Main Q484.Division Q484.Local Q484.Readout Q484.Scales Q484.Crystal Q484.Geometry
set_option maxHeartbeats 3500000
variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K]
local notation "J" => (I ⊕ (Bool × Fin 2))

theorem psiRawSampleScale {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (place : Ideal (𝓞 K)) [place.IsMaximal]
    (d eF : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (extra : ℕ := 0) :
    ∃ c : ℕ, Fintype.card J + extra ≤ c ∧ ∀ᶠ i in atTop,
      let m := seq i
      let N := m^(2*r)
      let p := ⌈smoothR m^31⌉₊
      let q := ⌊(N:ℝ)^δ⌋₊
      ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F] [IsScalarTower ℚ K F],
        (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF →
        0 < q ∧ c ≤ p^2 ∧ Fintype.card J ≤ c ∧
        3 * ((p^2).choose 2 * Fintype.card J) < N^2 ∧
        3 * ((p^2)*(p^2)) < Fintype.card (J → ZMod N × ZMod N) ∧
        3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
          Fintype.card (Fin d → ZMod N)) * (p^2).choose c) < q^c := by
  have hk : 0 < 2*r := by omega
  let n := d+(eF+1)+Fintype.card J+extra
  obtain ⟨c,hc,ev⟩ := simultaneous_grid place n 1 hk hδ hδ'
  rw [Fintype.card_option,Fintype.card_fin,mul_one] at hc
  have hj : Fintype.card J + extra ≤ c := by unfold n at hc; omega
  refine ⟨c,hj,?_⟩
  filter_upwards [scale.m_top.eventually (ev 1 1), word_field_size scale hk eF BF] with i hm field
  intro m N p q _ F _ _ _ _ hfield
  obtain ⟨hq,hs,hi,hpop,_,hcount⟩ := hm
  have hf : Module.finrank ℚ F ≤ m^(eF+1) := (field F hfield).1
  have hN : m ≤ N := Nat.le_self_pow hk.ne' m
  have hn : Module.finrank K F ≤ N^(n^2+n+1) := by
    have hf' : Module.finrank K F ≤ Module.finrank ℚ F := by
      rw [← Module.finrank_mul_finrank ℚ K F]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    refine hf'.trans (hf.trans ((Nat.pow_le_pow_left hN (eF+1)).trans ?_))
    exact Nat.pow_le_pow_right (NeZero.pos N) (by unfold n; omega)
  refine ⟨hq,hs,(Nat.le_add_right _ extra).trans hj,?_,hpop.trans_le ?_,?_⟩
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

#print axioms psiRawSampleScale
end Q484.Signed.Direct

