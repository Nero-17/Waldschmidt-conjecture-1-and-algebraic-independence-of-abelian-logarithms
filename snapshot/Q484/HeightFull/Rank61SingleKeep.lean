import Q484.SignedFull.SingleSampleGrid83
import Q484.HeightFull.MarkedBasisProjection
namespace Q484.Height
open Q484.Crystal Q484.HeightGrid Q484.Scales Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.Criterion Filter Finset
open scoped Classical
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d ≃ SingleCol I (PairIndex I))
    {K : I → Type} [∀ i, Fintype (K i)]
theorem rank61SingleKeep :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ {E B : Type} [AddCommGroup E] [AddCommGroup B]
      (P Q : E) (hQ : N • Q = P)
      (basis : killedBy N E ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (base : I → E →+ B) (mark : ∀ i, K i → B)
      (proj : ∀ z : killedBy N E, ∀ i, base i z.val = (β.symm ((basis z).1 i)).val),
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {d₀ : ℕ} (idx : Fin d₀ ≃ Col I (PairIndex I))
      (keep : Multiplicative (Fin d₀ → ZMod N) → Prop) (chart : Finset Y),
    let π := e.symm ∘ collapseCol ∘ idx
    chart.card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y →
    chart.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y →
    (∀ y ∉ chart, keep (Multiplicative.ofAdd (y.toAdd ∘ π))) →
    let ok := manyNodeDoubleRows P Q hQ basis β β idx (manyNodeDoubleGood (fun z i => base i z) mark)
    let removed := univ.filter (fun y : Y => ¬ ok (y.toAdd ∘ π))
    let exc := univ.filter (fun y : Y => ¬ (keep (Multiplicative.ofAdd (y.toAdd ∘ π)) ∧ ok (y.toAdd ∘ π)))
    (exc \ removed).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
    exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      ∀ y ∉ exc, keep (Multiplicative.ofAdd (y.toAdd ∘ π)) ∧
        ok (y.toAdd ∘ π) := by
  filter_upwards [singleWindowKeep83 (K:=K) e] with m applyKeep
  intro k hk nz N E B _ _ P Q hQ basis β base mark proj Y d₀ idx keep chart π count half valid ok removed exc
  have row := Q484.HeightFull.markedBasisProjection basis β (AddMonoidHom.pi base) (fun x i => by
    have h := proj (basis.symm x) i
    rw [basis.apply_symm_apply] at h
    exact h)
  obtain ⟨bad,hb,good⟩ := applyKeep k hk P Q hQ basis β (AddMonoidHom.pi base) mark row idx keep chart half valid
  have sub : exc ⊆ bad := by
    intro y hy
    by_contra h
    exact (mem_filter.mp hy).2 (good y h)
  have extra : exc \ removed ⊆ chart := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hy
    by_contra h
    apply (mem_filter.mp h₁).2
    exact ⟨valid y h, by by_contra hn; exact h₂ (mem_filter.mpr ⟨mem_univ _,hn⟩)⟩
  refine ⟨(Nat.mul_le_mul_right _ (card_le_card extra)).trans count,
    (Nat.mul_le_mul_right _ (card_le_card sub)).trans hb,?_⟩
  intro y hy
  by_contra hn
  exact hy (mem_filter.mpr ⟨mem_univ _,hn⟩)
#print axioms rank61SingleKeep
end Q484.Height
