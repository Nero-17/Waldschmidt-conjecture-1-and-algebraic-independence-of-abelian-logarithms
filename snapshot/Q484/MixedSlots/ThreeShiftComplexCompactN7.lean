import Q484.MixedSlots.ThreeShiftComplexOutsideN7
import Q484.HeightFull.MarkedUnitFundamental
import Q484.MixedSlots.ThreeShiftPeriods

namespace Q484.MixedSlots
open Q484.Crystal Q484.JointCrystal Q484.HeightFull
open scoped PeriodPair
set_option backward.isDefEq.respectTransparency true

theorem threeShiftComplexCompactN7 {E : Type} [AddCommGroup E] (L : PeriodPair)
    (q : ℂ →+ E) (Λ : ℤ × ℤ →+ ℂ) (surj : Function.Surjective q)
    (exactness : ∀ z, q z = 0 ↔ z ∈ Set.range Λ)
    (range_eq : Set.range Λ = (L.lattice : Set ℂ)) :
    ∃ (K : Set ℂ) (rep : E → ℂ) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
      (∀ y, rep y ∈ K ∧ q (rep y) = y) ∧
      (∀ a y, rep y - rep a ∈ K ∧ q (rep y - rep a) = y-a) ∧
      ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∀ a y : E, (¬ ∃ u : ℂ, q u = y-a ∧ ‖u‖ ≤ δ/(3*N)) →
        ‖tracePeriodZeta L (rep y - rep a)‖ ≤ C / (δ/(3*N)) ∧
        ‖℘[L] (rep y - rep a)‖ ≤ C / (δ/(3*N))^2 ∧
        ‖℘'[L] (rep y - rep a)‖ ≤ C / (δ/(3*N))^3 := by
  have ker (z : ℂ) : q z = 0 ↔ z ∈ L.lattice := by
    change q z = 0 ↔ z ∈ (L.lattice : Set ℂ)
    rw [← range_eq,exactness]
  obtain ⟨S,hS,reduce⟩ := markedUnitPeriodFundamental L Λ (by
    intro z hz
    obtain ⟨i,hi⟩ := (exactness z).mp ((ker z).mpr hz)
    exact ⟨i,hi.symm⟩)
  choose rep mem lift using show ∀ y, ∃ z ∈ S, q z = y from by
    intro y
    obtain ⟨w,hw⟩ := surj y
    obtain ⟨z,hz,i,hi⟩ := reduce w
    have zero : q (Λ i) = 0 := (exactness _).mpr ⟨i,rfl⟩
    rw [hi,map_add,zero,add_zero] at hw
    exact ⟨z,hz,hw⟩
  let K := S ∪ (fun x : ℂ × ℂ => x.1 - x.2) '' (S ×ˢ S)
  have hK : IsCompact K := hS.union ((hS.prod hS).image (continuous_fst.sub continuous_snd))
  have diff (a y : E) : rep y - rep a ∈ K ∧ q (rep y - rep a) = y-a :=
    ⟨Or.inr ⟨(rep y,rep a),⟨mem y,mem a⟩,rfl⟩,by rw [map_sub,lift,lift]⟩
  obtain ⟨C,hC,bound⟩ := threeShiftComplexOutside_expN7 L q ker K hK
  exact ⟨K,rep,C,hK,hC,fun y => ⟨Or.inl (mem y),lift y⟩,diff,
    fun N hn δ hd h1 a y miss => bound N hn δ hd h1 a y miss _ (diff a y).1 (diff a y).2⟩

#print axioms threeShiftComplexCompactN7
end Q484.MixedSlots
