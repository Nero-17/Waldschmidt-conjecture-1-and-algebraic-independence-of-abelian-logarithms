import Q484.MixedSlots.ThreeShiftEtaCompactN7
namespace Q484.MixedSlots
open Q484.Crystal Q484.ChartPhysical
open scoped PeriodPair
theorem threeShiftEtaMarkedN7 {E : Type} [AddCommGroup E] (L : PeriodPair)
    (q : ℂ →+ E) (ker : ∀ z, q z = 0 ↔ z ∈ L.lattice)
    (η : L.lattice.toAddSubgroup →+ ℂ) (K : Set ℂ) (hK : IsCompact K) (b c : ℂ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ z ∈ K, (¬ ∃ u : ℂ, q u = q (z+b) ∧ ‖u‖ ≤ δ/(3*N)) →
      ∀ v : L.lattice.toAddSubgroup, v.val = N • z → ∀ j : Fin 3,
      ‖(![η v/N + c - tracePeriodZeta L (z+b), ℘[L] (z+b), ℘'[L] (z+b)] : Fin 3 → ℂ) j‖ ≤
        C / (δ/(3*N))^3 := by
  obtain ⟨B,hb,h⟩ := threeShiftEtaCompactN7 L η K hK
  have hc : IsCompact ((fun z : ℂ => z+b) '' K) :=
    hK.image (continuous_id.add continuous_const)
  obtain ⟨C,hC,t⟩ := threeGridComplexTripleN7 L q ker _ hc (B + ‖c‖) (add_nonneg hb (norm_nonneg _))
  refine ⟨C,hC,?_⟩
  intro N hn δ hd h1 z hz miss v hv j
  have hw : ‖η v / N + c‖ ≤ B + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (h N hn z hz v hv) (le_refl _))
  exact t N hn δ hd h1 0 (q (z+b)) (by simpa only [sub_zero] using miss)
    (z+b) ⟨z,hz,rfl⟩ (sub_zero _).symm (η v / N + c) hw j
#print axioms threeShiftEtaMarkedN7
end Q484.MixedSlots
