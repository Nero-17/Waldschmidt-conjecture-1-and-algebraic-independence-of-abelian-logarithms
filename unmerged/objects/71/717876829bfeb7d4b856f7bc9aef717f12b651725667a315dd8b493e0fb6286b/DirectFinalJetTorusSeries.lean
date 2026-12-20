import Q484.SignedFull.DirectFinalJetExpUnits
import Q484.SignedFull.DirectFinalJetExpSeries
import Q484.MixedFull.TorusJet
namespace Q484.Signed.Direct
open Q484.Mixed MvPowerSeries Multiplicative
noncomputable section
variable {K J : Type} [Field K] [CharZero K] [Fintype J] {n : ℕ}
def finalJetTorusSeries (y : Kˣ) (v : Fin n → K) : (MvPowerSeries (Fin n) K)ˣ :=
  Units.map C.toMonoidHom y * finalJetExpUnit finalJetExp finalJetExp_zero finalJetExp_add (ofAdd v)
theorem finalJetTorusSeries_coeff (y : J → Kˣ) (v : J → Fin n → K) (a : J → ℤ) (k : Fin n → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm k)
      (∏ j, (↑(finalJetTorusSeries (y j) (v j) ^ a j) : MvPowerSeries (Fin n) K)) =
      torusJet y a (fun i => ∑ j, (a j : K) * v j i) k := by
  have h : (∑ j, a j • v j) = (fun i => ∑ j, (a j : K) * v j i) := by
    ext i
    simp [Finset.sum_apply,zsmul_eq_mul]
  have hp {L : Type} [CommMonoid L] (f : J → Lˣ) :
      (↑(∏ j, f j) : L) = ∏ j, (↑(f j) : L) := map_prod (Units.coeHom L) f _
  rw [← hp]
  simp only [finalJetTorusSeries, mul_zpow, Finset.prod_mul_distrib]
  rw [finalJetExpUnit_prod, h, Units.val_mul, finalJetExpUnit_val]
  have hc : (∏ j, (Units.map (C : K →+* MvPowerSeries (Fin n) K).toMonoidHom (y j)) ^ a j : (MvPowerSeries (Fin n) K)ˣ).val =
      C (∏ j, (y j : K)^a j) := by
    simp only [← map_zpow, ← map_prod, Units.coe_map, hp, Units.val_zpow_eq_zpow_val]
    rfl
  rw [hc,coeff_C_mul,finalJetExp_coeff_fun]
  rfl
#print axioms finalJetTorusSeries_coeff
end
end Q484.Signed.Direct
