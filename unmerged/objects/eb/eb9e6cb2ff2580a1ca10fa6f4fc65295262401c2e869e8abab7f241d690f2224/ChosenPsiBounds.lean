import Q484.HeightFull.ChosenMarkedBounds
import Q484.HeightFull.ChosenPsiJet
import Q484.HeightFull.ChosenTransportCosts

namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial Q484.Smooth
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {F A I J : Type} [Field F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F)

    (x : A → F) {T : Type} (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ) (k : Fin d → ℕ)

theorem chosenPsiDegree {N : ℕ} (hk : (∑ i,k i) ≤ N) :
    (jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut).totalDegree ≤ cut + N := by
  refine jetCut_degree _ _ _ fun h _ => markedCoordinate_degree h N (terms h)
    (fun t => chosenMarkedJet e row col W (q h t) x k) c (index h) ?_
  intro t _
  simpa using (chosenMarkedJet_degree e row col W (q h t) x k
    (chosenTransportDegree row col)).trans (Nat.mul_le_mul_right 1 hk)

theorem chosenPsiArch (σ : F →+* ℂ) (H : ℕ → T → ℝ) {B : ℝ}
    (hB : 1 ≤ B) (hc : ∀ i, ‖σ (c i)‖ ≤ B)
    (hp : ∀ h ≤ cut, ∀ t ∈ terms h, 0 ≤ H h t)
    (hw : ∀ h ≤ cut, ∀ t ∈ terms h, ∀ b : Fin (∑ i,k i) → Fin d,
      ‖σ ((((∑ i,k i).factorial : F)⁻¹) * eval x
        (wordDeriv (fun i p => ∑ j, W (e i) j * pderiv j p) b (q h t)))‖ ≤ H h t)
    (m : MarkParam I J →₀ ℕ) :
    ‖σ ((jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut).coeff m)‖ ≤
      ∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms h,
        ((d:ℝ)*d)^(∑ i,k i) * H h t * B^h := by
  have he := simplexMass_partial (MvPolynomial.map σ
    (jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut)) {m}
  rw [Finset.sum_singleton, coeff_map] at he
  refine he.trans ?_
  simp only [jetCut, MarkSeries.layer, chosenPsiSeries, markedLayer, map_sum]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun h hh => ?_)
  have hcut := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [map_mul, map_prod]
  have hjet := chosenMarkedJet_mass e row col W (q h t) x k σ zero_le_one
    (hp h hcut t ht) (chosenTransportMass row col σ) (hw h hcut t ht)
  rw [mul_one] at hjet
  refine (simplexMass_mul _ _).trans (mul_le_mul hjet ?_ (simplexMass_nonneg _)
    ((simplexMass_nonneg _).trans hjet))
  have hs (a : MarkParam I J) : simplexMass (MvPolynomial.map σ (smallCoordinate c a)) ≤ B := by
    cases a with
    | inl j => rw [smallCoordinate, MvPolynomial.map_X]; exact (simplexMass_X _).trans hB
    | inr i => rw [smallCoordinate, map_C]; exact (simplexMass_C _).trans (hc i)
  refine (simplexMass_prod _ _).trans ((Finset.prod_le_prod₀
    (fun _ _ => simplexMass_nonneg _) (fun _ _ => hs _)).trans ?_)
  simp

#print axioms chosenPsiDegree
#print axioms chosenPsiArch
end
end Q484.HeightGrid
