import Q484.HeightFull.MarkedUnitPairClear
import Q484.JointCrystal.ManyNodeAwayModel
import Q484.HeightFull.HpSlopeWindow
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.HeightFull Finset Q484.Height.MarkedUnit
open scoped Classical
set_option maxHeartbeats 2200000
variable {I A₀ A₁ : Type} [LinearOrder I] [Fintype I] [AddCommGroup A₀] [AddCommGroup A₁]
    {J : I → Type} [∀ i, Fintype (J i)] {d N : ℕ} [NeZero N]
theorem manyNodeAwayWindows (idx : Fin d ≃ Col I (PairIndex I))
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (Q : I → A₁) (mark : ∀ i, J i → A₁) (aux : ∀ i, J i → Fin 3 → A₁)
    (X₀ : A₀ → ℝ) (X : A₁ → ℝ) (R : ℝ)
    (h₀ : ManyNodeAwayModel N X₀ R) (h : ManyNodeAwayModel N X R) :
    ∃ bad : CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N),
      (∀ r, ∑ b, (bad b r).card ≤ Fintype.card (CurveBoxBlock I) + 15 * ∑ i, Fintype.card (J i)) ∧
      ∀ y, curveBoxChartKeep idx bad y →
      let P := fun i => curveBoxMarkedPoint β Q i (y (idx.symm .scalar)) (curveBoxPair idx (.inl i) y)
      (∀ i, P i ≠ 0 ∧ X (P i) ≤ R) ∧
      (∀ i j, ∀ w ∈ slopeWindow (mark i j) (aux i j), P i + w ≠ 0 ∧ X (P i + w) ≤ R) ∧
      (∀ j, let z := curveBoxTorsion β (curveBoxPair idx (.inr (.inl j)) y)
            z ≠ 0 ∧ X z ≤ R) ∧
      (∀ j, let z := curveBoxTorsion β₀ (curveBoxPair idx (.inr (.inr j)) y)
            z ≠ 0 ∧ X₀ z ≤ R) := by
  obtain ⟨fixed,hf,gf⟩ := h₀ 0 (curveBoxTorsion β₀) (curveBoxTorsion_injective β₀)
    (by intro x; rw [smul_zero]; exact (β₀.symm (x 0,x 1)).property) {0}
  obtain ⟨moving,hm,gm⟩ := h 0 (curveBoxTorsion β) (curveBoxTorsion_injective β)
    (by intro x; rw [smul_zero]; exact (β.symm (x 0,x 1)).property) {0}
  choose bad hb good using fun (i : I) (r : ZMod N) =>
    h (r.val • Q i) (curveBoxMarkedPoint β Q i r)
      (fun _ _ hv => neg_injective (curveBoxTorsion_injective β (add_left_cancel hv)))
      (by
        intro x
        unfold curveBoxMarkedPoint
        rw [smul_add,show N • curveBoxTorsion β (-x) = 0 from
          (β.symm ((-x) 0,(-x) 1)).property,add_zero]) (hpSlopeWindow mark aux (.inl i))
  refine ⟨Sum.elim bad (Sum.elim (fun _ _ => moving) (fun _ _ => fixed)),?_,?_⟩
  · intro r
    have hw := hpSlopeWindowCard mark aux
    simp only [Fintype.sum_sum_type,Fintype.card_sum,CurveBoxBlock,Sum.elim_inl,Sum.elim_inr] at *
    have hh := sum_le_sum (s:=univ) (fun i _ => hb i r)
    simp [hpSlopeWindow] at hw hh
    simp at hf hm ⊢
    omega
  intro y hy P
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    simpa only [sub_zero] using good i _ _ (hy (.inl i)) 0 (hpSlopeWindowZero mark aux (.inl i))
  · intro i j w hw
    simpa only [sub_neg_eq_add] using good i _ _ (hy (.inl i)) (-w)
      (hpSlopeWindowSub mark aux i j (slopeWindow_neg _ _ _ hw))
  · intro j
    simpa only [sub_zero] using gm _ (hy (.inr (.inl j))) 0 (mem_singleton_self _)
  · intro j
    simpa only [sub_zero] using gf _ (hy (.inr (.inr j))) 0 (mem_singleton_self _)
#print axioms manyNodeAwayWindows
end Q484.JointCrystal
