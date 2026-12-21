import Q484.MixedSlots.ThreeGridTripleLiftN7
import Q484.MixedSlots.ThreeShiftEtaPointN7
namespace Q484.MixedSlots
open Q484.Crystal Q484.ChartPhysical
open scoped PeriodPair
set_option backward.isDefEq.respectTransparency true
theorem threeShiftEtaLiftN7 {E : Type} [AddCommGroup E] (L : PeriodPair)
    (q : ℂ →+ E) (Λ : ℤ × ℤ →+ ℂ) (surj : Function.Surjective q)
    (exactness : ∀ z, q z = 0 ↔ z ∈ Set.range Λ)
    (range_eq : Set.range Λ = (L.lattice : Set ℂ))
    (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ u ∉ L.lattice, ∀ p : L.lattice.toAddSubgroup,
      tracePeriodZeta L (u + p.val) = tracePeriodZeta L u + η p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ a y : E, (¬ ∃ u : ℂ, q u = y-a ∧ ‖u‖ ≤ δ/(3*N)) →
      ∀ w : ℂ, q w = y-a → ∀ u : L.lattice.toAddSubgroup, u.val = N • w →
      ∀ j : Fin 3, ‖(![η u/N-tracePeriodZeta L w, ℘[L] w, ℘'[L] w] : Fin 3 → ℂ) j‖ ≤
        C / (δ/(3*N))^3 := by
  have ker (z : ℂ) : q z = 0 ↔ z ∈ L.lattice := by
    change q z = 0 ↔ z ∈ (L.lattice : Set ℂ)
    rw [← range_eq,exactness]
  obtain ⟨rep,C,lift,hC,h⟩ := threeShiftEtaPointN7 L q Λ surj exactness range_eq η
  refine ⟨C,hC,?_⟩
  intro N hn δ hd h1 a y miss w hw u hu j
  letI : NeZero N := ⟨hn.ne'⟩
  have kill : N • (y-a) = 0 := by
    rw [← hw,← map_nsmul,← hu]
    exact (ker _).mpr u.property
  obtain ⟨v,hv,bound⟩ := h N hn δ hd h1 a y kill miss
  have he : q (rep y - rep a) = y-a := by rw [map_sub,lift,lift]
  have hz : rep y - rep a ∉ L.lattice := by
    intro hm
    have eq := (ker _).mpr hm
    exact miss ⟨0,by rw [map_zero,← he,eq],by rw [norm_zero]; positivity⟩
  have hk : q.ker ≤ L.lattice.toAddSubgroup := fun x hx => (ker x).mp hx
  have eq := (threeGridTripleLiftN7 L N η shift q hk (rep y - rep a) w hz
    (he.trans hw.symm) v u hv hu).2
  rw [eq]
  exact bound j
#print axioms threeShiftEtaLiftN7
end Q484.MixedSlots
