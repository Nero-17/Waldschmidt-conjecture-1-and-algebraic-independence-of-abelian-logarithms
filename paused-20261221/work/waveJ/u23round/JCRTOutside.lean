import Q484.Criterion.SelectedCRT
import Q484.Quant.SelectedOutside

namespace Q484.Criterion
open NumberField Q484.Spectral
open scoped nonZeroDivisors

variable {F L : Type} [Field F] [NumberField F]

/-- Choose all archimedean representatives in the finite CRT classes. -/
theorem selected_grid_lifts_with_outside (q : ℕ) (ξ : F) (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (D : ∀ m : Ideal (RingOfIntegers F),
      Ideal (RingOfIntegers F) → L → Submodule (R m) F)
    (splitModulus : ∀ v ∈ s, ∀ i : L, ∀ b : (RingOfIntegers F)⁰,
      ∃ I J : Ideal (RingOfIntegers F), I ⊔ J = ⊤ ∧
        (∀ x ∈ I, localMultiple (2 ^ q) (D v v i : Set F)
          (algebraMap (RingOfIntegers F) F x / algebraMap (RingOfIntegers F) F b.val)) ∧
        (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → v ≠ m → ∀ y ∈ J,
          localMultiple (2 ^ q) (D m v i : Set F)
            (algebraMap (RingOfIntegers F) F y / algebraMap (RingOfIntegers F) F b.val)))
    (Λ : Ideal (RingOfIntegers F) → L → AddSubgroup F)
    (hΛ : ∀ v ∈ s, ∀ i, ∀ z ∈ Λ v i, ∀ m : Ideal (RingOfIntegers F), m.IsMaximal →
      localMultiple (2 ^ q) (D m v i : Set F) z)
    (valid : Ideal (RingOfIntegers F) → L → F → Prop)
    (select : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ Λ v i ∧ valid v i z)
    (c : Ideal (RingOfIntegers F) → L → F)
    {A : Type} (T : A → F) (sample : Ideal (RingOfIntegers F) → L → A → F)
    (indices : Finset L)
    (loc : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ m → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R m)
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      ∃ b : RingOfIntegers F, b ∉ m ∧ algebraMap (RingOfIntegers F) F b * ξ ∈
        Q484.Readout.shiftIdeal q T)
    (clear : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      ∀ v ∈ s, ∀ i ∈ indices, ∀ d ∈ D m v i, ∀ a, d * sample v i a ∈ R m) :
    ∃ lift : Ideal (RingOfIntegers F) → L → F,
      (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ v ∈ s, v ≠ m → ∀ i,
        localMultiple (2 ^ q) (D m v i : Set F) (lift v i)) ∧
      (∀ m : Ideal (RingOfIntegers F), m ∈ s → m.IsMaximal → ∀ i,
        localMultiple (2 ^ q) (D m m i : Set F) (ξ * c m i - lift m i)) ∧
      (∀ v ∈ s, ∀ i, valid v i (lift v i)) ∧
      ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s → ∀ a,
        localMultiple (2 ^ q) (R m : Set F)
          (ξ * T a - ∑ v ∈ s, ∑ i ∈ indices, lift v i * sample v i a) := by
  classical
  obtain ⟨lift, hoff, hon, hv⟩ :=
    selected_grid_lifts q ξ s R D splitModulus Λ hΛ valid select c
  refine ⟨lift, hoff, hon, hv, ?_⟩
  intro m hm hs a
  obtain ⟨z, hz, ez⟩ := Q484.Quant.localShiftProduct (loc m hm) (hξ m hm hs) a
  have each : ∀ v i, ∃ d : F, v ∈ s → i ∈ indices →
      d ∈ R m ∧ lift v i * sample v i a = 2 ^ q * d := by
    intro v i
    by_cases h : v ∈ s
    · obtain ⟨d, hd, ed⟩ := hoff m hm v h (fun e => hs (e ▸ h)) i
      exact ⟨d * sample v i a, fun _ hi =>
        ⟨clear m hm hs v h i hi d hd a, by rw [ed, mul_assoc]⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose d hd using each
  refine ⟨z - ∑ v ∈ s, ∑ i ∈ indices, d v i, (R m).sub_mem hz
    ((R m).sum_mem fun v h => (R m).sum_mem fun i hi => (hd v i h hi).1), ?_⟩
  rw [ez, mul_sub, Finset.mul_sum]
  apply congrArg (fun x => 2 ^ q * z - x)
  refine Finset.sum_congr rfl fun v h => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (hd v i h hi).2

/-- Apply the two local checks to the same corrected entry. -/
theorem crt_entry_all_places (q : ℕ) (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F) (x : F)
    (outside : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      localMultiple (2 ^ q) (R m : Set F) x)
    (inside : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∈ s →
      localMultiple (2 ^ q) (R m : Set F) x) :
    ∀ m : Ideal (RingOfIntegers F), m.IsMaximal →
      localMultiple (2 ^ q) (R m : Set F) x := by
  classical
  intro m hm
  by_cases h : m ∈ s
  · exact inside m hm h
  · exact outside m hm h

end Q484.Criterion
