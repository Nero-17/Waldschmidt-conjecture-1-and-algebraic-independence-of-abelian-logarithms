import Q484.HeightFull.MarkedOrbitSlopeUnique
import Q484.HeightFull.MarkedOrbitLocalNear
namespace Q484.HeightFull
open Q484.Height Filter Topology
theorem markedOrbitSlopeNear (p : ℕ) [hp : Fact p.Prime]
    {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]
    [T2Space A] [TotallyDisconnectedSpace A] (loc : G →+ A) (inj : Function.Injective loc)
    (log : A →+ ℚ_[p]) (q : G →+ ℚ_[p]) (actual : A → ℚ_[p])
    (eq : ∀ᶠ x in comap loc (𝓝 0), q x = actual (loc x))
    (exp : ℚ_[p] → A) (exp0 : exp 0 = 0) (m : ℕ) (hm : 0 < m)
    (law : ∀ n : ℕ, m ∣ n → ∀ X₀ : A,
      ‖log (n • X₀)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ n • X₀ = exp (log (n • X₀)))
    (F : ℚ_[p] → ℚ_[p]) (slope : Tendsto (fun z => F z / z) (𝓝[≠] 0) (𝓝 1))
    (value : ∀ x z, ‖z‖ ≤ ((p:ℝ)^6)⁻¹ → z ≠ 0 → loc x = exp z → actual (loc x) = F z) :
    log.comp loc = q := by
  obtain ⟨k,hk,near⟩ := markedOrbitLocalNear loc eq
  apply markedOrbitSlopeUnique p (log.comp loc) q F slope (k*m) (Nat.mul_pos hk hm)
  · intro x hz
    apply inj
    rw [map_zero, map_nsmul]
    change log (loc ((k*m) • x)) = 0 at hz
    rw [map_nsmul] at hz
    exact (law _ (dvd_mul_left m k) (loc x)).2.trans ((congrArg exp hz).trans exp0)
  · intro x hn
    have ha : q ((k*m) • x) = actual (loc ((k*m) • x)) := by
      rw [mul_smul]
      exact near _
    rw [ha]
    refine value _ _ ?_ hn ?_
    · change ‖log (loc ((k*m) • x))‖ ≤ _
      rw [map_nsmul]
      have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
      exact (law _ (dvd_mul_left m k) (loc x)).1.trans
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide)))
    · change loc ((k*m) • x) = exp (log (loc ((k*m) • x)))
      rw [map_nsmul]
      exact (law _ (dvd_mul_left m k) (loc x)).2
#print axioms markedOrbitSlopeNear
end Q484.HeightFull
