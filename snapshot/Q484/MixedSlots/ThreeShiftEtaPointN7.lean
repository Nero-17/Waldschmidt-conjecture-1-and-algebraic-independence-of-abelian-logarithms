import Q484.MixedSlots.ThreeShiftEtaCompactN7
import Q484.MixedSlots.ThreeShiftComplexCompactN7

namespace Q484.MixedSlots
open Q484.Crystal
open scoped PeriodPair
set_option backward.isDefEq.respectTransparency true

theorem threeShiftEtaPointN7 {E : Type} [AddCommGroup E] (L : PeriodPair)
    (q : ℂ →+ E) (Λ : ℤ × ℤ →+ ℂ) (surj : Function.Surjective q)
    (exactness : ∀ z, q z = 0 ↔ z ∈ Set.range Λ)
    (range_eq : Set.range Λ = (L.lattice : Set ℂ))
    (η : L.lattice.toAddSubgroup →+ ℂ) :
    ∃ (rep : E → ℂ) (C : ℝ), (∀ y, q (rep y) = y) ∧ 1 ≤ C ∧
      ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∀ a y : E, N • (y-a) = 0 →
        (¬ ∃ u : ℂ, q u = y-a ∧ ‖u‖ ≤ δ/(3*N)) →
        ∃ v : L.lattice.toAddSubgroup, v.val = N • (rep y - rep a) ∧
          ∀ j : Fin 3,
            ‖(![η v/N-tracePeriodZeta L (rep y - rep a), ℘[L] (rep y - rep a),
              ℘'[L] (rep y - rep a)] : Fin 3 → ℂ) j‖ ≤ C / (δ/(3*N))^3 := by
  have ker (z : ℂ) : q z = 0 ↔ z ∈ L.lattice := by
    change q z = 0 ↔ z ∈ (L.lattice : Set ℂ)
    rw [← range_eq,exactness]
  obtain ⟨K,rep,_,hK,_,lift,diff,_⟩ :=
    threeShiftComplexCompactN7 L q Λ surj exactness range_eq
  obtain ⟨C,hC,bound⟩ := threeShiftEtaTripleN7 L q ker η K hK
  refine ⟨rep,C,fun y => (lift y).2,hC,?_⟩
  intro N hn δ hd hu a y kill miss
  obtain ⟨hz,he⟩ := diff a y
  have mem : N • (rep y - rep a) ∈ L.lattice :=
    (ker _).mp (by rw [map_nsmul,he,kill])
  exact ⟨⟨_,mem⟩,rfl,bound N hn δ hd hu a y miss _ hz he ⟨_,mem⟩ rfl⟩

#print axioms threeShiftEtaPointN7
end Q484.MixedSlots
