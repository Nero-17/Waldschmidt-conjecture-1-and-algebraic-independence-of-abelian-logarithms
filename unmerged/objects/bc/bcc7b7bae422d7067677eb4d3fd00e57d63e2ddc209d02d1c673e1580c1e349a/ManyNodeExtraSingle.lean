import Q484.SignedFull.DirectFinalJetExtra
import Q484.JointCrystal.ManyNodeCenterPhase
namespace Q484.JointCrystal
open Q484.Crystal Q484.Mixed Q484.Signed.Direct MvPowerSeries
noncomputable section
variable {I J K : Type} [Field K] {d : ℕ} (e : Fin d ≃ Col I J)

theorem manyNodeExtraZero (x : K) (tor : (Fin d → ℕ) → K) (k : Fin d → ℕ) :
    finalJetExtraValue e x 0 tor k = tor k := by
  let T : MvPowerSeries (Fin d) K := fun i => tor (Finsupp.equivFunOnFinite i)
  have h (j : Fin d → ℕ) : coeff (Finsupp.equivFunOnFinite.symm j) T = tor j := by
    exact congrArg tor (Finsupp.equivFunOnFinite.apply_symm_apply j)
  have ht := finalJetExtraValue_coeff e x 0 T k
  simp only [h, finalScalarSeries, pow_zero, one_mul] at ht
  exact ht

theorem manyNodeExtraSingle [Fintype J] [DecidableEq J] (x : K) (ρ : J → Kˣ)
    (t : J) (a : ℤ) (dir : J → Fin d → K) (k : Fin d → ℕ) :
    finalJetExtraValue e x 0 (torusJet ρ (Pi.single t (-a))
      (fun l => ∑ j, ((Pi.single t (-a) : J → ℤ) j : K) * dir j l)) k =
      (ρ t : K) ^ (-a) * ∏ l, ((-(a : K) * dir t l) ^ k l / ((k l).factorial : K)) := by
  rw [manyNodeExtraZero,torusJet]
  have hw (l : Fin d) : (∑ j, ((Pi.single t (-a) : J → ℤ) j : K) * dir j l) =
      -(a : K) * dir t l := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  simp only [hw]
  rw [Finset.prod_eq_single t]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

#print axioms manyNodeExtraSingle
end
end Q484.JointCrystal
