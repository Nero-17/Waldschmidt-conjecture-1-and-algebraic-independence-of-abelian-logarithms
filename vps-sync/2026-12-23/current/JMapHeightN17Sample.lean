import Q484.HeightFull.ChosenJinSample
namespace Q484.MovingCompare
open Q484.PositiveSection Q484.AddChange Q484.Local Q484.Smooth NumberField Finset
open scoped NumberField Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem n17_sample {F I V : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I]
    {c : ℕ} {R A B H : ℝ} {x : I → V → F} (geo : ChainShiftJetGeometry c R A B H x)
    (threshold : c+c < ⌈R^31⌉₊^2) :
    ∃ (sample : Finset I) (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
      (b : FinitePlace F → ℝ),
      sample.Nonempty ∧ sample.card = ⌈R^31⌉₊^2 ∧
      (∀ l (i : I), (sample.filter fun y => i+y ∈ bad l).card ≤ c) ∧
      (∀ l (i : I), (sample.filter fun y => i+y ∈ bad' l).card ≤ c) ∧
      (∀ v, 0 ≤ b v) ∧ (∀ s, coefficientCost s b (fun _ => 0) ≤ B) ∧
      (∀ v i, i ∉ bad v → ∀ j, v (x i j) ≤ Real.exp (b v)) ∧
      (∀ v i, i ∉ bad' v → ∀ j, ‖v.embedding (x i j)‖ ≤ Real.exp A) ∧
      ∀ (v : FinitePlace F) (w : InfinitePlace F) (i : I),
        ∃ y ∈ sample, i+y ∉ bad v ∧ i+y ∉ bad' w ∧
          ∀ j, v (x (i+y) j) ≤ Real.exp (b v) ∧
            ‖w.embedding (x (i+y) j)‖ ≤ Real.exp A := by
  obtain ⟨sample,bad,arch,b,hs,hcard,hf,ha,hb,hcost,hfin,harch⟩ := chosenJinSample geo
  refine ⟨sample,bad,arch,b,hs,hcard,hf,ha,hb,hcost,hfin,harch,?_⟩
  intro v w i
  let Fbad := sample.filter fun y => i+y ∈ bad v
  let Abad := sample.filter fun y => i+y ∈ arch w
  have hlt : (Fbad ∪ Abad).card < sample.card :=
    (card_union_le _ _).trans_lt ((Nat.add_le_add (hf v i) (ha w i)).trans_lt
      (threshold.trans_eq hcard.symm))
  obtain ⟨y,hy,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have h₁ : i+y ∉ bad v := fun h => hout (mem_union.mpr (.inl (mem_filter.mpr ⟨hy,h⟩)))
  have h₂ : i+y ∉ arch w := fun h => hout (mem_union.mpr (.inr (mem_filter.mpr ⟨hy,h⟩)))
  exact ⟨y,hy,h₁,h₂,fun j => ⟨hfin v _ h₁ j,harch w _ h₂ j⟩⟩
#print axioms n17_sample
end Q484.MovingCompare
