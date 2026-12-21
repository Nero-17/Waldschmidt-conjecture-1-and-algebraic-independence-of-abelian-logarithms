import Q484.MixedSlots.ThreeShiftEtaMarkedN7
import Q484.MixedSlots.ThreeGridTripleShiftLiftN7
import Q484.MixedSlots.ThreeShiftComplexCompactN7
namespace Q484.MixedSlots
open Q484.Crystal Q484.ChartPhysical
open scoped PeriodPair
theorem threeShiftEtaMarkedAllN7 {E : Type} [AddCommGroup E] (L : PeriodPair)
    (q : ℂ →+ E) (Λ : ℤ × ℤ →+ ℂ) (surj : Function.Surjective q)
    (exactness : ∀ z, q z = 0 ↔ z ∈ Set.range Λ)
    (range_eq : Set.range Λ = (L.lattice : Set ℂ))
    (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ t ∉ L.lattice, ∀ p : L.lattice.toAddSubgroup,
      tracePeriodZeta L (t + p.val) = tracePeriodZeta L t + η p)
    (b c : ℂ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ w : ℂ, (¬ ∃ u : ℂ, q u = q w - (-q b) ∧ ‖u‖ ≤ δ/(3*N)) →
      ∀ v : L.lattice.toAddSubgroup, v.val = N • w → ∀ j : Fin 3,
      ‖(![η v/N + c - tracePeriodZeta L (w+b), ℘[L] (w+b), ℘'[L] (w+b)] : Fin 3 → ℂ) j‖ ≤
        C / (δ/(3*N))^3 := by
  obtain ⟨K,rep,_,hK,_,lift,_,_⟩ := threeShiftComplexCompactN7 L q Λ surj exactness range_eq
  have ker (z : ℂ) : q z = 0 ↔ z ∈ L.lattice := by
    change q z = 0 ↔ z ∈ (L.lattice : Set ℂ)
    rw [← range_eq,exactness]
  obtain ⟨C,hC,bound⟩ := threeShiftEtaMarkedN7 L q ker η K hK b c
  refine ⟨C,hC,?_⟩
  intro N hn δ hd h1 w miss v hv j
  letI : NeZero N := ⟨hn.ne'⟩
  obtain ⟨hz,he⟩ := lift (q w)
  have miss' : ¬ ∃ u : ℂ, q u = q (rep (q w)+b) ∧ ‖u‖ ≤ δ/(3*N) := by
    rw [map_add,he]
    simpa only [sub_neg_eq_add] using miss
  have reg : rep (q w)+b ∉ L.lattice := fun h =>
    miss' ⟨0,by rw [map_zero,(ker _).mpr h],by rw [norm_zero]; positivity⟩
  have mem : N • rep (q w) ∈ L.lattice := (ker _).mp (by
    rw [map_nsmul,he,← map_nsmul,← hv]
    exact (ker _).mpr v.property)
  have eq := (threeGridTripleShiftLiftN7 L N η shift q (fun x hx => (ker x).mp hx)
    b c _ w reg he ⟨_,mem⟩ v rfl hv).2
  rw [eq]
  exact bound N hn δ hd h1 _ hz miss' ⟨_,mem⟩ rfl j
#print axioms threeShiftEtaMarkedAllN7
end Q484.MixedSlots
