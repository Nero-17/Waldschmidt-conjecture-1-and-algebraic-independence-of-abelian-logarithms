import Q484.MixedFull.JetConvolution
import Q484.MixedFull.ProductJet

namespace Q484.Signed.Direct
open Q484.Mixed MvPowerSeries
variable {K G : Type} [CommSemiring K] {n : ℕ}

theorem jetConvolution_coeff_mul (P Q : MvPowerSeries (Fin n) K) (k : Fin n → ℕ) :
    jetConvolution (fun i => coeff (Finsupp.equivFunOnFinite.symm i) P)
      (fun i => coeff (Finsupp.equivFunOnFinite.symm i) Q) k =
    coeff (Finsupp.equivFunOnFinite.symm k) (P * Q) := by
  have ev (i : Fin n → ℕ) (t : Fin n) : Finsupp.equivFunOnFinite.symm i t = i t :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply i) t
  rw [jetConvolution, MvPowerSeries.coeff_mul]
  refine Finset.sum_bij (fun i _ =>
    (Finsupp.equivFunOnFinite.symm (k-i), Finsupp.equivFunOnFinite.symm i)) ?_ ?_ ?_ ?_
  · intro i hi
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    ext t
    simp only [Finsupp.add_apply, ev, Pi.sub_apply]
    exact Nat.sub_add_cancel ((Finset.mem_Iic.mp hi) t)
  · intro i _ j _ h
    exact Finsupp.equivFunOnFinite.symm.injective (congrArg Prod.snd h)
  · intro p hp
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have ht (t : Fin n) : p.1 t + p.2 t = k t := by
      simpa only [Finsupp.add_apply,ev] using congrArg (fun z => z t) h
    refine ⟨fun t => p.2 t, Finset.mem_Iic.mpr ?_, Prod.ext ?_ ?_⟩
    · intro t
      exact (Nat.le_add_left _ _).trans_eq (ht t)
    · ext t
      simp only [ev,Pi.sub_apply]
      rw [← ht t, Nat.add_sub_cancel]
    · ext t
      exact ev _ _
  · intro i _
    rfl

theorem productJet_convolution_coeff_mul [DecidableEq G] (J : ℕ)
    (P Q : G → MvPowerSeries (Fin n) K) :
    productJet J (fun y => jetConvolution (fun i => coeff (Finsupp.equivFunOnFinite.symm i) (P y))
      (fun i => coeff (Finsupp.equivFunOnFinite.symm i) (Q y))) =
    productJet J (fun y k => coeff (Finsupp.equivFunOnFinite.symm k) (P y * Q y)) := by
  apply congrArg (productJet J)
  funext y k
  exact jetConvolution_coeff_mul (P y) (Q y) k

#print axioms productJet_convolution_coeff_mul
end Q484.Signed.Direct
