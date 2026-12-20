import Q484.Stopping.Space
namespace Q484.Crystal
open Q484.Stopping
variable {K μ C ι : Type} [Field K] [CharZero K] [Fintype μ] [Fintype ι]

/-- A rational equation space containing one family of matrix-unit images
contains all rational basis vectors in the corresponding multiplicity slice. -/
theorem exceptionFourRationalSlice (F : Set (ι → ℤ)) (b : μ → ι → ℚ)
    (v : μ → C → K) (hv : LinearIndependent ℚ v)
    (hm : ∀ a : C, (fun i => ∑ j, v j a * (b j i : K)) ∈ equationSpace K F)
    (j : μ) : (fun i => (b j i : K)) ∈ equationSpace K F := by
  rw [equationSpace_iff]
  intro f hf
  let r : μ → ℚ := fun m => ∑ i, (f i : ℚ) * b m i
  have rr (m : μ) : (r m : K) = ∑ i, (f i : K) * (b m i : K) := by
    simp [r]
  have he : ∑ m, r m • v m = 0 := by
    funext a
    have h := (equationSpace_iff K F _).mp (hm a) f hf
    simp only [integralForm_apply,Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Rat.smul_def,rr,Finset.sum_mul]
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
  have hj := Fintype.linearIndependent_iff.mp hv r he j
  rw [integralForm_apply,← rr,hj,Rat.cast_zero]

theorem exceptionFourRationalSupport {Λ : Type} {M C : Λ → Type}
    [∀ l, Fintype (M l)] (F : Set (ι → ℤ))
    (b : ∀ l, M l → ι → ℚ) (v : ∀ l, M l → C l → K)
    (hv : ∀ l, LinearIndependent ℚ (v l))
    (hm : ∀ l, ∀ a : C l, (fun i => ∑ j, v l j a * (b l j i : K)) ∈ equationSpace K F) :
    Submodule.span K (Set.range fun z : Σ l, M l => fun i => (b z.1 z.2 i : K)) ≤
      equationSpace K F := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨l,j⟩,rfl⟩
  exact exceptionFourRationalSlice F (b l) (v l) (hv l) (hm l) j

#print axioms exceptionFourRationalSupport
end Q484.Crystal
