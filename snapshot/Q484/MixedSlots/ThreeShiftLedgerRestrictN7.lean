import Q484.CrystalFull.DescendThreeLedgerN7
import Q484.MixedSlots.ThreeShiftFixedCostN7

namespace Q484.MixedSlots
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull
open Q484.Height Q484.Crystal Q484.ChartPhysical Q484.Mixed Q484.FourierCut
open scoped NumberField Classical

theorem threeShiftLedgerRestrictN7 {K A S G V W : Type} [Field K] [NumberField K] [Add G]
    (t : G ≃ A) (good : A → Prop) (charges : S → A → K)
    (den : Ideal (𝓞 K)) (r : InfinitePlace K → ℝ)
    (sample : Finset G) {c n N deg : ℕ} {Z b H cost L M : ℝ}
    (fees : 1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
      1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
      Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z)
    (hlog : Real.log (n:ℝ) ≤ Real.log ((sample.card.factorial^c : ℕ):ℝ) + cost)
    (hL : L ≤ Real.log (1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1))) +
      Real.log 2 + b + sample.card * H)
    (ledger : den ≠ ⊥ ∧ (∀ u y, good y → IdealClears den (charges u y)) ∧
      (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace K) u y, good y →
        ‖v.embedding (charges u y)‖ ≤ Real.exp (r v)) ∧
      normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r =
        Real.log (n:ℝ) + deg * Real.log ((12*N^4:ℕ):ℝ) + Real.log (Real.exp (L+cost)) + deg * Real.log M)
    (keep : V → W → G → G → Prop)
    (rows : ∀ v w x, ∃ s : Finset G, s ⊆ sample ∧ sample.card ≤ s.card + 2*c ∧
      ∀ y ∈ s, keep v w x y ∧ good (t (x+y))) :
    den ≠ ⊥ ∧ (∀ v, 0 ≤ r v) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r ≤
      3 * Z * Real.log 2 + 2 * cost + deg * Real.log ((12*N^4:ℕ):ℝ) + deg * Real.log M ∧
    ∀ v w x, ∃ s : Finset G, s ⊆ sample ∧ sample.card ≤ s.card + 2*c ∧
      ∀ y ∈ s, keep v w x y ∧ ∀ u, IdealClears den (charges u (t (x+y))) ∧
        ∀ σ : InfinitePlace K, ‖σ.embedding (charges u (t (x+y)))‖ ≤ Real.exp (r σ) := by
  obtain ⟨hd,hclear,hr,harch,eq⟩ := ledger
  refine ⟨hd,hr,threeShiftFixedCostN7 sample fees hlog hL eq,?_⟩
  intro v w x
  obtain ⟨s,hs,hcard,hg⟩ := rows v w x
  refine ⟨s,hs,hcard,?_⟩
  intro y hy
  obtain ⟨hkeep,hgood⟩ := hg y hy
  exact ⟨hkeep,fun u => ⟨hclear u _ hgood,fun σ => harch σ u _ hgood⟩⟩

#print axioms threeShiftLedgerRestrictN7
end Q484.MixedSlots
