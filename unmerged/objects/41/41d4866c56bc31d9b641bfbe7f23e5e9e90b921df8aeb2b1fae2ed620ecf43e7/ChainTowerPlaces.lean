import Q484.Quant.WordPlaces
import Q484.Local.PlaceIndex
import Q484.Division.Fields
import Q484.Scales.Paper
namespace Q484.JointCrystal
open NumberField Q484.Quant Q484.Local Q484.Scales Filter Module
open scoped Classical
set_option maxHeartbeats 1000000

theorem curveTowerPlaces {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [FiniteDimensional K F]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {N e : ℕ} (hn : 2 * finrank ℚ K ≤ N) (hd : finrank K F ≤ N ^ e) :
    (receivingPlaces F place).card + Fintype.card (InfinitePlace F) ≤ N ^ (e+1) := by
  rw [receivingPlaces_card]
  have h : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : InfinitePlace F => (1:ℕ))
      (g := fun v => v.mult) (fun v _ => by unfold InfinitePlace.mult; split <;> decide))
  refine (Nat.add_le_add (word_places p place F) h).trans ?_
  rw [← two_mul, ← finrank_mul_finrank ℚ K F, ← mul_assoc, pow_succ']
  exact Nat.mul_le_mul hn hd

theorem curveTowerPlacesEventually {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {m degree : ℕ → ℕ} (scale : PaperScale m degree) {k : ℕ} (hk : 0 < k)
    (tower : ℕ → IntermediateField K Ω)
    {a : ℕ} (hd : ∀ᶠ j in atTop, finrank K (tower j) ≤ (m j ^ k)^a) :
    ∀ᶠ j in atTop, ∀ [NumberField (tower j)] [FiniteDimensional K (tower j)],
      (receivingPlaces (tower j) place).card + Fintype.card (InfinitePlace (tower j)) ≤ (m j ^ k)^(a+1) := by
  filter_upwards [hd, scale.m_top.eventually (eventually_ge_atTop (2 * finrank ℚ K))] with j hj hm
  intro _ _
  exact curveTowerPlaces p place (hm.trans (Nat.le_self_pow hk.ne' _)) hj

#print axioms curveTowerPlacesEventually
end Q484.JointCrystal
