import Q484Recovery073
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 1800000

theorem recovery068 {J : Type} [Fintype J] [Nonempty J] (L : ℕ)
    (B D U : ℝ) (hU : 1 ≤ U)
    (hL : (L : ℝ) ≤ (2 : ℝ) ^ (B * U))
    (hJ : (Fintype.card J : ℝ) ≤ (2 : ℝ) ^ (D * U)) :
    ∃ U' : ℝ, 1 ≤ U' ∧ U ≤ U' ∧ U' ≤ (max 0 (max B D) + 1)*U ∧
      ∃ N : ℕ, (N : ℝ) ≤ U' ∧ L ≤ 2^N ∧ Fintype.card J ≤ 2^N ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ 2 →
        a * (log (Fintype.card ((Fin (2*L+1) × Bool) × J)) / log 2) ≤ 10*U' := by
  obtain ⟨N,_,hl,hj,hn,ha⟩ := recovery073 (J := J) L B D U hU hL hJ
  have hu : U ≤ (max 0 (max B D) + 1)*U :=
    le_mul_of_one_le_left (zero_le_one.trans hU) (le_add_of_nonneg_left (le_max_left _ _))
  exact ⟨_,hU.trans hu,hu,le_rfl,N,hn,hl,hj,ha⟩

theorem recovery068_charge {J S : Type} [Fintype J] [Nonempty J]
    [Fintype S] [Nontrivial S] (L : ℕ) (B D U : ℝ) (hU : 1 ≤ U)
    (hL : (L : ℝ) ≤ (2 : ℝ) ^ (B * U))
    (hJ : (Fintype.card J : ℝ) ≤ (2 : ℝ) ^ (D * U))
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : S → ℝ × ℝ) (d : S → Type) [∀ i, Fintype (d i)]
    (Z : (∀ i, d i) → ℂ) (w : ((Fin (2*L+1) × Bool) × J) → ℂ)
    (V : ((Fin (2*L+1) × Bool) × J) → (∀ i, d i) → ℂ)
    (expand : Z = ∑ i, w i • V i) (M : ℝ) (hm : 0 ≤ M)
    (single : ∀ i, f.cost S p d (V i) ≤ M) :
    let a := f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2))
    0 ≤ a → a ≤ 2 → f.cost S p d Z ≤ M + 10*((max 0 (max B D) + 1)*U) := by
  intro a ha hb
  obtain ⟨U',_,_,hu,_,_,_,_,hc⟩ := recovery068 (J := J) L B D U hU hL hJ
  exact (actualWeightedCost29 f hf p d Z w V expand M hm single).trans
    (add_le_add le_rfl ((hc a ha hb).trans (mul_le_mul_of_nonneg_left hu (by norm_num))))
end Q484.Spectral
