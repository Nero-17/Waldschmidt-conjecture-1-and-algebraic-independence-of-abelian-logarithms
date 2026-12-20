import Q484.CrystalFull.JetULift

namespace Q484.CrystalFull
open MvPowerSeries
noncomputable section

variable {σ F : Type*} [CommRing F]

private def jetTransposeFun (p : PowerSeries (MvPowerSeries σ F)) :
    MvPowerSeries σ (PowerSeries F) :=
  fun d => PowerSeries.mk fun n => coeff d (PowerSeries.coeff n p)

private theorem jetTransposeFun_coeff (p : PowerSeries (MvPowerSeries σ F))
    (d : σ →₀ ℕ) (n : ℕ) :
    PowerSeries.coeff n (coeff d (jetTransposeFun p)) = coeff d (PowerSeries.coeff n p) :=
  PowerSeries.coeff_mk n (fun k => coeff d (PowerSeries.coeff k p))

private def jetTranspose : PowerSeries (MvPowerSeries σ F) →+*
    MvPowerSeries σ (PowerSeries F) where
  toFun := jetTransposeFun
  map_zero' := by
    ext d n
    simp [jetTransposeFun_coeff]
  map_one' := by
    classical
    ext d n
    rw [jetTransposeFun_coeff, PowerSeries.coeff_one, coeff_one]
    split_ifs <;> simp_all [PowerSeries.coeff_one, coeff_one]
  map_add' p q := by
    ext d n
    simp only [jetTransposeFun_coeff, map_add]
  map_mul' p q := by
    classical
    ext d n
    simp only [jetTransposeFun_coeff, PowerSeries.coeff_mul, coeff_mul, map_sum]
    exact Finset.sum_comm

def jetSlice : MvPowerSeries (Option σ) F →+* MvPowerSeries σ (PowerSeries F) :=
  jetTranspose.comp (optionEquivLeft σ F).toRingHom

theorem jetSlice_coeff_option (f : MvPowerSeries (Option σ) F) (d : σ →₀ ℕ) (n : ℕ) :
    PowerSeries.coeff n (coeff d (jetSlice f)) = coeff (d.optionElim n) f :=
  (jetTransposeFun_coeff (optionEquivLeft σ F f) d n).trans
    (coeff_coeff_optionEquivLeft f n d)

theorem jetSlice_index (d : σ →₀ ℕ) (n : ℕ) :
    d.optionElim n = d.mapDomain some + Finsupp.single none n := by
  classical
  ext i
  cases i with
  | none =>
    simp
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [Finsupp.mapDomain_add, ha, hb]
    | single i k => simp [Finsupp.mapDomain_single]
  | some j => simp [Finsupp.mapDomain_apply_of_injective (Option.some_injective σ)]

theorem jetSlice_coeff (f : MvPowerSeries (Option σ) F) (d : σ →₀ ℕ) (n : ℕ) :
    PowerSeries.coeff n (coeff d (jetSlice f)) =
      coeff (d.mapDomain some + Finsupp.single none n) f := by
  rw [jetSlice_coeff_option, jetSlice_index]

@[simp] theorem jetSlice_jetULift (a : PowerSeries F) :
    jetSlice (jetULift (σ := σ) a) = C a := by
  classical
  ext d n
  by_cases h : d = 0
  · subst d
    rw [jetSlice_coeff]
    simp
  · have he : ∃ j, d j ≠ 0 := by
      by_contra! hz
      exact h (Finsupp.ext hz)
    obtain ⟨j,hj⟩ := he
    rw [jetSlice_coeff_option, jetULift_coeff_zero _ _ j (by simpa using hj)]
    simp [coeff_C,h]

end
end Q484.CrystalFull

