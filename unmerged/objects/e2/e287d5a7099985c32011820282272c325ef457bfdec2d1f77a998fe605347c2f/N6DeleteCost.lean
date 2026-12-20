import Q484.HeightFull.Rank61SingleKeep
import Q484.HeightFull.Rank61DeleteSingle
import Q484.HeightFull.ChosenGeneratorDeleteAll
namespace Q484.Height
open Q484.Crystal Q484.HeightGrid Q484.Scales Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.Criterion Filter Finset
open scoped Classical
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d ≃ SingleCol I (PairIndex I))
    {K : I → Type} [∀ i, Fintype (K i)]
theorem n6DeleteCost :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ {E B : Type} [AddCommGroup E] [AddCommGroup B]
      (P Q : E) (hQ : N • Q = P)
      (basis : killedBy N E ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (base : I → E →+ B) (mark : ∀ i, K i → B)
      (proj : ∀ z : killedBy N E, ∀ i, base i z.val = (β.symm ((basis z).1 i)).val),
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {d₀ : ℕ} (idx : Fin d₀ ≃ Col I (PairIndex I)),
    ∀ (keep : Multiplicative (Fin d₀ → ZMod N) → Prop), (∀ z, keep z ↔
      ∀ i, chosenGeneratorBase β (z.toAdd ∘ idx.symm) i ≠ 0) →
    let π := e.symm ∘ collapseCol ∘ idx
    let ok := manyNodeDoubleRows P Q hQ basis β β idx (manyNodeDoubleGood (fun z i => base i z) mark)
    let removed := univ.filter (fun y : Y => ¬ ok (y.toAdd ∘ π))
    let exc := univ.filter (fun y : Y => ¬ (keep (Multiplicative.ofAdd (y.toAdd ∘ π)) ∧ ok (y.toAdd ∘ π)))
    (exc \ removed).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
    exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      ∀ y ∉ exc, keep (Multiplicative.ofAdd (y.toAdd ∘ π)) ∧ ok (y.toAdd ∘ π) := by
  filter_upwards [rank61SingleKeep (K:=K) e, chosenDeleteBudget (2 * Fintype.card I)] with m useRows budget
  intro k hk nz N E B _ _ P Q hQ basis β base mark proj Y d₀ idx keep spec π
  obtain ⟨chart,hc,hv⟩ := rank61DeleteSingle e β (Equiv.refl Y)
  refine useRows k hk P Q hQ basis β base mark proj idx keep chart hc ?_ ?_
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.pos_of_ne_zero nz.out) 2)
    calc
      _ = chart.card * N^2 * (2 * ⌊smoothR m⌋₊^40) := by ring
      _ ≤ (Fintype.card I + 2) * Fintype.card Y * (2 * ⌊smoothR m⌋₊^40) := Nat.mul_le_mul_right _ hc
      _ = Fintype.card Y * ((2 * Fintype.card I + 4) * ⌊smoothR m⌋₊^40) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (budget k hk)
  · intro y hy
    apply (spec _).2
    intro i
    change chosenGeneratorBase β ((y.toAdd ∘ π) ∘ idx.symm) i ≠ 0
    have he : (y.toAdd ∘ π) ∘ idx.symm = (y.toAdd ∘ e.symm) ∘ collapseCol := by
      funext j
      simp [π]
    rw [he]
    exact hv y hy i
#print axioms n6DeleteCost
theorem n6DeleteRows :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ {E B : Type} [AddCommGroup E] [AddCommGroup B]
      (P Q : E) (hQ : N • Q = P)
      (basis : killedBy N E ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (base : I → E →+ B) (mark : ∀ i, K i → B)
      (proj : ∀ z : killedBy N E, ∀ i, base i z.val = (β.symm ((basis z).1 i)).val),
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {d₀ : ℕ} (idx : Fin d₀ ≃ Col I (PairIndex I)),
    let keep := fun z : Multiplicative (Fin d₀ → ZMod N) =>
      ∀ i, chosenGeneratorBase β (z.toAdd ∘ idx.symm) i ≠ 0
    let π := e.symm ∘ collapseCol ∘ idx
    let ok := manyNodeDoubleRows P Q hQ basis β β idx (manyNodeDoubleGood (fun z i => base i z) mark)
    ∃ exc : Finset Y, let removed := univ.filter (fun y : Y => ¬ ok (y.toAdd ∘ π))

    (exc \ removed).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
    exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      ∀ y ∉ exc, keep (Multiplicative.ofAdd (y.toAdd ∘ π)) ∧ ok (y.toAdd ∘ π) := by
  filter_upwards [n6DeleteCost (K:=K) e] with m rows
  intro k hk nz N E B _ _ P Q hQ basis β base mark proj Y d₀ idx keep π ok
  have h := rows k hk P Q hQ basis β base mark proj idx keep (fun _ => Iff.rfl)
  exact ⟨_, h⟩
#print axioms n6DeleteRows
end Q484.Height


