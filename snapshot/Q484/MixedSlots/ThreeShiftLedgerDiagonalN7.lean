import Q484.MixedSlots.ThreeShiftLedgerKeptN7

namespace Q484.MixedSlots
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull
open Q484.Height Q484.Crystal Q484.ChartPhysical Q484.Mixed Q484.FourierCut
open scoped NumberField Classical

theorem threeShiftLedgerDiagonalN7 {K A G V W I : Type} [Field K] [NumberField K] [Add G]
    {P : I → Type} [∀ i, AddCommGroup (P i)]
    (t : G ≃ A) (T : ∀ g : G, ∀ i, P i)
    (sample : Finset G) (charges : ↥sample → A → K)
    (den : Ideal (𝓞 K)) (r : InfinitePlace K → ℝ)
    {c n N deg : ℕ} {Z b H cost L M : ℝ}
    (fees : 1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
      1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
      Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z)
    (hlog : Real.log (n:ℝ) ≤ Real.log ((sample.card.factorial^c : ℕ):ℝ) + cost)
    (hL : L ≤ Real.log (1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1))) +
      Real.log 2 + b + sample.card * H)
    (ledger : let good := fun a : A => ∀ i, T (t.symm a) i ≠ 0 ∧ N • T (t.symm a) i = 0;
      den ≠ ⊥ ∧ (∀ u y, good y → IdealClears den (charges u y)) ∧
      (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace K) u y, good y →
        ‖v.embedding (charges u y)‖ ≤ Real.exp (r v)) ∧
      normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r =
        Real.log (n:ℝ) + deg * Real.log ((12*N^4:ℕ):ℝ) + Real.log (Real.exp (L+cost)) + deg * Real.log M)
    {exc : V → Finset G} {bad : W → Finset G}
    (rows : ∀ v w x (s : Finset G), s ⊆ sample →
      ∃ u : Finset G, u ⊆ s ∧ s.card ≤ u.card + 2*c ∧
        ∀ y ∈ u, x+y ∉ exc v ∧ x+y ∉ bad w ∧
          ∀ i, T (x+y) i ≠ 0 ∧ N • T (x+y) i = 0)
    {s : Finset G} (hs : s ⊆ sample) :
    den ≠ ⊥ ∧ (∀ v, 0 ≤ r v) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r ≤
      3 * Z * Real.log 2 + 2 * cost + deg * Real.log ((12*N^4:ℕ):ℝ) + deg * Real.log M ∧
    ∀ v w x, ∃ kept : Finset G, kept ⊆ s ∧ s.card ≤ kept.card + 2*c ∧
      ∀ i : ↥sample, i.val ∈ kept → x+i.val ∉ exc v ∧ x+i.val ∉ bad w ∧
        IdealClears den (charges i (t (x+i.val))) ∧
        ∀ σ : InfinitePlace K, ‖σ.embedding (charges i (t (x+i.val)))‖ ≤ Real.exp (r σ) := by
  let good := fun a : A => ∀ i, T (t.symm a) i ≠ 0 ∧ N • T (t.symm a) i = 0
  let keep := fun (v : V) (w : W) (x y : G) => x+y ∉ exc v ∧ x+y ∉ bad w
  obtain ⟨hd,hr,hcost,_⟩ := threeShiftLedgerRestrictN7 (n:=n) (N:=N) (deg:=deg)
    (M:=M) t good charges den r sample fees hlog hL ledger keep
    (threeShiftLedgerKeptN7 t T rows (Finset.Subset.refl sample))
  refine ⟨hd,hr,hcost,?_⟩
  intro v w x
  obtain ⟨kept,hsub,hcard,hkept⟩ := threeShiftLedgerKeptN7 t T rows hs v w x
  refine ⟨kept,hsub,hcard,?_⟩
  intro i hi
  obtain ⟨⟨he,hb⟩,hg⟩ := hkept i.val hi
  exact ⟨he,hb,ledger.2.1 i _ hg,fun σ => ledger.2.2.2.1 σ i _ hg⟩

#print axioms threeShiftLedgerDiagonalN7
end Q484.MixedSlots
