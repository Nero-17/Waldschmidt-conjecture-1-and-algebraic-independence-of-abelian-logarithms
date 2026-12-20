import Q484.Stopping.Space

namespace Q484.MixedSlots
open Q484.Stopping
variable {ι : Type*} [DecidableEq ι]

def supportForms (S : Set ι) : Set (ι → ℤ) :=
  {f | ∃ i, i ∉ S ∧ f = Pi.single i 1}

theorem support_form_bound {S : Set ι} {f : ι → ℤ} (hf : f ∈ supportForms S)
    (i : ι) : (f i).natAbs ≤ 1 := by
  obtain ⟨j, _, rfl⟩ := hf
  simp only [Pi.single_apply]
  split_ifs <;> decide

variable [Fintype ι]

theorem support_single (K : Type*) [Field K] (i : ι) (x : ι → K) :
    integralForm K (Pi.single i 1) x = x i := by
  simp [integralForm_apply, Pi.single_apply, ite_mul]

theorem support_initial {K : Type*} [Field K] {S : Set ι} {x : ι → K}
    (hx : ∀ i, i ∉ S → x i = 0) :
    ∀ f ∈ supportForms S, integralForm K f x = 0 := by
  rintro f ⟨i, hi, rfl⟩
  rw [support_single, hx i hi]

theorem mem_supportSpace_iff (K : Type*) [Field K] (S : Set ι) (x : ι → K) :
    x ∈ equationSpace K (supportForms S) ↔ ∀ i, i ∉ S → x i = 0 := by
  rw [equationSpace_iff]
  refine ⟨?_, support_initial⟩
  intro hx i hi
  rw [← support_single K i x]
  exact hx _ ⟨i, hi, rfl⟩

end Q484.MixedSlots
