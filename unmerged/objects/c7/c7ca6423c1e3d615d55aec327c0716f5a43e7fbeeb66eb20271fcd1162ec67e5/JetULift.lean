import Q484.CrystalFull.JetZeroRestriction

namespace Q484.CrystalFull
open MvPowerSeries
noncomputable section
variable {σ F : Type*} [CommRing F]

private def jetUIndex : Unit ↪ Option σ :=
  ⟨fun _ => none, fun _ _ _ => Subsingleton.elim _ _⟩

def jetULift : PowerSeries F →+* MvPowerSeries (Option σ) F :=
  (MvPowerSeries.rename jetUIndex).toRingHom

@[simp] theorem jetULift_X :
    jetULift (PowerSeries.X : PowerSeries F) = (X none : MvPowerSeries (Option σ) F) :=
  rename_X jetUIndex ()

@[simp] theorem jetULift_C (a : F) :
    jetULift (PowerSeries.C a) = (C a : MvPowerSeries (Option σ) F) :=
  rename_C jetUIndex a

@[simp] theorem jetULift_coeff (f : PowerSeries F) (n : ℕ) :
    coeff (Finsupp.single none n) (jetULift (σ := σ) f) = PowerSeries.coeff n f := by
  have h := coeff_embDomain_rename (jetUIndex (σ := σ)) f (Finsupp.single () n)
  rw [Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_single] at h
  exact h

theorem jetULift_coeff_zero (f : PowerSeries F) (d : Option σ →₀ ℕ)
    (j : σ) (hj : d (some j) ≠ 0) : coeff d (jetULift f) = 0 := by
  apply coeff_rename_eq_zero (jetUIndex (σ := σ)) f
  rintro ⟨w,hw⟩
  have hw' : w = Finsupp.single () (w ()) := by
    exact Finsupp.ext fun i => by cases i; simp
  rw [hw', Finsupp.mapDomain_single] at hw
  apply hj
  rw [← hw]
  simp [jetUIndex]

@[simp] theorem jetZeroRestriction_jetULift (f : PowerSeries F) :
    jetZeroRestriction (jetULift (σ := σ) f) = f := by
  apply PowerSeries.ext
  intro n
  rw [jetZeroRestriction_coeff, jetULift_coeff]

theorem jetULift_injective : Function.Injective (jetULift (σ := σ) (F := F)) :=
  Function.LeftInverse.injective (g := jetZeroRestriction) jetZeroRestriction_jetULift

theorem jetULift_pderiv_none (f : PowerSeries F) :
    pderiv none (jetULift (σ := σ) f) = jetULift (PowerSeries.derivative f) := by
  classical
  ext d
  by_cases h : ∀ j, d (some j) = 0
  · have hd : d = Finsupp.single none (d none) := by
      ext i
      cases i <;> simp [h]
    rw [hd, ← jetZeroRestriction_coeff, jetZeroRestriction_pderiv,
      jetZeroRestriction_jetULift, jetULift_coeff]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    rw [coeff_pderiv, jetULift_coeff_zero f _ j (by simpa using hj),
      jetULift_coeff_zero _ d j hj, zero_mul]

theorem jetULift_pderiv_some (f : PowerSeries F) (j : σ) :
    pderiv (some j) (jetULift f) = 0 := by
  classical
  ext d
  rw [coeff_pderiv, jetULift_coeff_zero f _ j (by simp), zero_mul, map_zero]

end
end Q484.CrystalFull

