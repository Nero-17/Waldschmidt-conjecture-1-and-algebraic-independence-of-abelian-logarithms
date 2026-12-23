import N50_Data
import U28
import Q484.Spectral.OrdinaryEnvelope

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 1500000

/-- The correction can be arbitrary. Its budget uses the full entry space
of the original indicator, before the network is rescaled (5199–5201). -/
theorem n50_transport {S J : Type} [Fintype S] [Fintype J]
    (support : J → Set S) (B : J → Type) [∀ j, Fintype (B j)]
    (hb : ∀ j, 0 < Fintype.card (B j))
    (D : S → Type) [∀ i, Fintype (D i)]
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → B j))
    (Z G E : (∀ i, D i) → ℝ) (split : originalIndicator support B D read = Z + G + E)
    (b q : ℕ) (hq : 0 < q) (p : S → ℝ × ℝ) (o : S) (V : (∀ i, D i) → ℂ) :
    let budget := siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)
    0 ≤ budget ∧ geodesicLogBound p D V budget := by
  intro budget
  have data := n50_original_data support B hb D read Z G E split b q hq
  have card : Fintype.card (∀ i, D i) = ∏ i, Fintype.card (D i) := data.2.2.1
  have pos : 0 < Fintype.card (∀ i, D i) := data.2.2.2.1
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  have hi (i : S) : 0 < Fintype.card (D i) := Fintype.card_pos_iff.mpr ⟨x i⟩
  have logs (n : ℕ) (hn : 0 < n) : 0 ≤ log (n : ℝ) / log 2 :=
    div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ n from hn)))
      (log_nonneg (by norm_num))
  have hd : 0 ≤ siteDiameter p := (Real.sqrt_nonneg _).trans (length_le_siteDiameter p o o)
  have hcost : 0 ≤ budget := mul_nonneg hd (logs _ pos)
  refine ⟨hcost, (geodesicLogBound_iff _ _ _ hcost).mpr ?_⟩
  intro T ht _ y hy
  have ord : T.ordinary := ht.1
  by_cases hv : V = 0
  · rw [hv, ord.zero]
    exact hcost
  have moved := ord.transport S (fun _ => y o) y D V hv
  rw [ord.collapse S (y o) D V hv, zero_add] at moved
  refine moved.trans ?_
  have nz (i : S) (_ : i ∈ Finset.univ) : (Fintype.card (D i) : ℝ) ≠ 0 := by
    exact_mod_cast (hi i).ne'
  unfold budget
  rw [card, Nat.cast_prod, Real.log_prod nz, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    ((hy o i).trans (length_le_siteDiameter p o i)) (logs _ (hi i))

end Q484.Spectral
