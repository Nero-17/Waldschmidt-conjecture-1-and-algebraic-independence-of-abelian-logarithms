import Q484.JointCrystal.ManyNodeExtraSingle
namespace Q484.JointCrystal
open Q484.Crystal Q484.Mixed Q484.Signed.Direct MvPowerSeries
noncomputable section
variable {I J K : Type} [Field K] [Fintype J] {d : ℕ} (e : Fin d ≃ Col I J)

theorem manyNodeExtraScalar (x : K) (r : ℕ) (ρ : J → Kˣ) (dir : J → Fin d → K)
    (k : Fin d → ℕ) :
    finalJetExtraValue e x r (torusJet ρ 0
      (fun l => ∑ j, (((0 : J → ℤ) j : ℤ) : K) * dir j l)) k =
      coeff (Finsupp.equivFunOnFinite.symm k) (finalScalarSeries e x r) := by
  unfold finalJetExtraValue jetConvolution
  rw [Finset.sum_eq_single 0]
  · simp [torusJet]
  · intro b _ hb
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    have hz : b i ≠ 0 := hi
    unfold torusJet
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz])]
    simp
  · simp

theorem manyNodeExtraScalarSum (x : K) (ρ : J → Kˣ) (dir : J → Fin d → K)
    (k : Fin d → ℕ) (s : Finset ℕ) (a : ℕ → K) :
    (∑ r ∈ s, a r * finalJetExtraValue e x r (torusJet ρ 0
      (fun l => ∑ j, (((0 : J → ℤ) j : ℤ) : K) * dir j l)) k) =
    coeff (Finsupp.equivFunOnFinite.symm k)
      (∑ r ∈ s, C (a r) * (C x + X (e.symm .scalar) : MvPowerSeries (Fin d) K) ^ r) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [manyNodeExtraScalar,coeff_C_mul]
  rfl
#print axioms manyNodeExtraScalarSum
end
end Q484.JointCrystal
