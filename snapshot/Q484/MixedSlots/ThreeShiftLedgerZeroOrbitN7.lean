import Q484.MixedSlots.ThreeShiftLedgerZeroCountN7
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.JointCrystal Q484.Mixed Q484.FourierCut

theorem threeShiftLedgerZeroOrbitN7 {K L M A ι : Type} [Fintype ι] [Field K] [Field L]
    [Algebra K L] [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M]
    {N d : ℕ} [NeZero N] (E : ι → WeierstrassCurve.Affine K)
    (betti : ∀ i, CurveBetti (E i) L)
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (slot : ι → Fin 2 ↪ Fin d)
    (off : ∀ γ i a j, j ∉ Set.range (slot i) → (U γ).val (slot i a) j = 0) :
    let points := threeGridBettiSlotPointN7 betti t slot
    let regular := fun x : Fin d → Fin N => ∀ i,
      (((x (slot i 0)).val : ZMod N), ((x (slot i 1)).val : ZMod N)) ≠ 0
    (∀ y i, N • points y i = 0) ∧
    ∃ bad : Finset (Multiplicative (Fin d → ZMod N)),
      bad.card * N^2 ≤ Fintype.card ι * Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      (∀ x, x ∈ bad ↔ ∃ i, points (t x) i = 0) ∧
      ∀ x, x ∉ bad ↔ (∀ i, points (t x) i ≠ 0) ∧
        ∀ γ, regular (residuePoint (t.symm (threeGridAction t (U γ) (t x))).toAdd) := by
  intro points regular
  obtain ⟨kill,bad,size,zero,all⟩ := threeShiftLedgerZeroCountN7 betti t slot
  exact ⟨kill,bad,size,zero,all
    (fun γ y => regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd))
    (threeShiftLedgerPreserveN7 E betti t U slot off)⟩

#print axioms threeShiftLedgerZeroOrbitN7
end Q484.MixedSlots
