import Q484.MixedSlots.ThreeShiftEtaMarkedAllN7
namespace Q484.MixedSlots
open Q484.Crystal Q484.ChartPhysical
open scoped PeriodPair Classical

theorem threeShiftPoleEtaN7 {I G : Type} [Fintype G] {E : I → Type} [∀ i, AddCommGroup (E i)]
    (i : I) (L : PeriodPair) (q : ℂ →+ E i) (Λ : ℤ × ℤ →+ ℂ) (surj : Function.Surjective q)
    (exactness : ∀ z, q z = 0 ↔ z ∈ Set.range Λ)
    (range_eq : Set.range Λ = (L.lattice : Set ℂ))
    (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ t ∉ L.lattice, ∀ p : L.lattice.toAddSubgroup,
      tracePeriodZeta L (t + p.val) = tracePeriodZeta L t + η p)
    (b c : ℂ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ δ : I → ℝ, (∀ l, 0 < δ l) →
      ∀ (a : ∀ l, E l) (y : ∀ l, G → E l) (hit : ∀ l, E l → Prop), a i = -(q b) →
      (∀ t, hit i t ↔ ∃ u : ℂ, q u = t - a i ∧ ‖u‖ ≤ δ i / (3*N)) →
      ∀ g : G, g ∉ (Finset.univ.filter fun x => ∃ l, hit l (y l x)) →
      ∀ w : ℂ, q w = y i g → ∀ v : L.lattice.toAddSubgroup, v.val = N • w → ∀ j : Fin 3,
      ‖(![η v/N + c - tracePeriodZeta L (w+b), ℘[L] (w+b), ℘'[L] (w+b)] : Fin 3 → ℂ) j‖ ≤
        C / (min (δ i) 1 / (3*N))^3 := by
  obtain ⟨C,hC,bound⟩ := threeShiftEtaMarkedAllN7 L q Λ surj exactness range_eq η shift b c
  refine ⟨C,hC,?_⟩
  intro N hn δ hd a y hit ha hh g hg w hw v hv j
  refine bound N hn _ (lt_min (hd i) zero_lt_one) (min_le_right _ _) w ?_ v hv j
  rw [hw, ← ha]
  rintro ⟨u,hu,hle⟩
  apply hg
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (hh _).mpr ⟨u,hu,?_⟩⟩
  exact hle.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))

#print axioms threeShiftPoleEtaN7
end Q484.MixedSlots
