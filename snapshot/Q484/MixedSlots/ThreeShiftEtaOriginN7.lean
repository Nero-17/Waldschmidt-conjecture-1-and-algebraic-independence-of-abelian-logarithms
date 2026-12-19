import Q484.MixedSlots.ThreeShiftEtaMarkedAllN7
namespace Q484.MixedSlots
open Q484.Crystal
open scoped PeriodPair
set_option backward.isDefEq.respectTransparency true

theorem threeShiftEtaOriginN7 {E : Type} [AddCommGroup E] (L : PeriodPair)
    (q : ℂ →+ E) (Λ : ℤ × ℤ →+ ℂ) (surj : Function.Surjective q)
    (exactness : ∀ z, q z = 0 ↔ z ∈ Set.range Λ)
    (range_eq : Set.range Λ = (L.lattice : Set ℂ))
    (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ t ∉ L.lattice, ∀ p : L.lattice.toAddSubgroup,
      tracePeriodZeta L (t + p.val) = tracePeriodZeta L t + η p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : L.lattice.toAddSubgroup, -q p.val = 0 ∧
      ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ w : ℂ, (¬ ∃ u : ℂ, q u = q w ∧ ‖u‖ ≤ δ/(3*N)) →
      ∀ v : L.lattice.toAddSubgroup, v.val = N • w →
        ![η v/N + η p - tracePeriodZeta L (w+p.val), ℘[L] (w+p.val), ℘'[L] (w+p.val)] =
        ![η v/N - tracePeriodZeta L w, ℘[L] w, ℘'[L] w] ∧
        ∀ j : Fin 3, ‖(![η v/N + η p - tracePeriodZeta L (w+p.val),
          ℘[L] (w+p.val), ℘'[L] (w+p.val)] : Fin 3 → ℂ) j‖ ≤ C / (δ/(3*N))^3 := by
  obtain ⟨C,hC,bound⟩ := threeShiftEtaMarkedAllN7 L q Λ surj exactness range_eq η shift 0 0
  have ker (z : ℂ) : q z = 0 ↔ z ∈ L.lattice := by
    change q z = 0 ↔ z ∈ (L.lattice : Set ℂ)
    rw [← range_eq,exactness]
  refine ⟨C,hC,fun p => ⟨by rw [(ker _).mpr p.property,neg_zero],?_⟩⟩
  intro N hn δ hd hu w miss v hv
  have hw : w ∉ L.lattice := fun h =>
    miss ⟨0,by rw [map_zero,(ker _).mpr h],by rw [norm_zero]; positivity⟩
  have hx : ℘[L] (w+p.val) = ℘[L] w := L.weierstrassP_add_coe w ⟨p.val,p.property⟩
  have hy : ℘'[L] (w+p.val) = ℘'[L] w := L.derivWeierstrassP_add_coe w ⟨p.val,p.property⟩
  have hb : η v/N + η p - tracePeriodZeta L (w+p.val) = η v/N - tracePeriodZeta L w := by
    rw [shift w hw p]
    abel
  rw [hb,hx,hy]
  exact ⟨rfl,fun j => by
    simpa only [add_zero] using bound N hn δ hd hu w
      (by simpa only [map_zero,neg_zero,sub_zero] using miss) v hv j⟩

#print axioms threeShiftEtaOriginN7
end Q484.MixedSlots
