import Mathlib

namespace Q484.N10Denom

variable {ι : Type*}

theorem dvd_product (places : Finset ι) (den : ι → ℕ)
    {v : ι} (hv : v ∈ places) :
    den v ∣ ∏ w ∈ places, den w :=
  Finset.dvd_prod_of_mem den hv

theorem product_ne_zero (places : Finset ι) (den : ι → ℕ)
    (hne : ∀ v ∈ places, den v ≠ 0) :
    (∏ v ∈ places, den v) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr hne

/-- One denominator for all local conditions, including an empty family. -/
theorem common_denominator (places : Finset ι) (P : ι → ℕ → Prop)
    (localDen : ∀ v ∈ places, ∃ n : ℕ, n ≠ 0 ∧ P v n)
    (extend : ∀ v ∈ places, ∀ m n : ℕ, m ∣ n → n ≠ 0 → P v m → P v n) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ v ∈ places, P v n := by
  classical
  have total : ∀ v : ι, ∃ n : ℕ, n ≠ 0 ∧ (v ∈ places → P v n) := by
    intro v
    by_cases hv : v ∈ places
    · obtain ⟨n, hn, hp⟩ := localDen v hv
      exact ⟨n, hn, fun _ => hp⟩
    · exact ⟨1, one_ne_zero, fun h => (hv h).elim⟩
  choose den hne hp using total
  have hn := product_ne_zero places den (fun v _ => hne v)
  refine ⟨_, hn, ?_⟩
  intro v hv
  exact extend v hv _ _ (dvd_product places den hv) hn (hp v hv)

theorem common_multiple (places : Finset ι) (den : ι → ℕ)
    (hne : ∀ v ∈ places, den v ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ v ∈ places, den v ∣ n :=
  ⟨_, product_ne_zero places den hne, fun _ hv => dvd_product places den hv⟩

end Q484.N10Denom
