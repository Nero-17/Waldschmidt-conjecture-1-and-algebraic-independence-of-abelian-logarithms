import Q484.SignedFull.KatoClear22

namespace Q484.Signed

theorem katoClearRational23 {p : ℕ} [Fact p.Prime]
    {M H : Type*} [AddCommGroup M] [AddCommGroup H]
    [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) H] [Module ℚ_[p] H]
    (down : M →ₗ[PowerSeries ℤ_[p]] H)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) down]
    (y : H) : ∃ n : ℕ, ∃ b, (p : ℚ_[p]) ^ n • y = down b := by
  obtain ⟨b,n,h,_⟩ := katoClear22 down y LinearMap.id down.toAddMonoidHom
    (AddMonoidHom.id H) (fun _ => rfl)
  exact ⟨n,b, by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, h]⟩

theorem katoTraceRational23 {p : ℕ} [Fact p.Prime]
    {M V H U Δ : Type*} [AddCommGroup M] [AddCommGroup V] [AddCommGroup H]
    [AddCommGroup U] [Group Δ] [Fintype Δ]
    [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) H]
    [Module (PowerSeries ℤ_[p]) V] [Module (PowerSeries ℤ_[p]) U]
    [Module ℚ_[p] H] [Module ℚ_[p] U]
    (down : M →ₗ[PowerSeries ℤ_[p]] H) (up : V →ₗ[PowerSeries ℤ_[p]] U)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) down]
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) up]
    (r : M →+ V) (c : V →+ M) (a : Δ → V →+ V)
    (tr : ∀ b, r (c b) = ∑ x : Δ, a x b) (deg : ∀ b, c (r b) = Fintype.card Δ • b)
    (act : Δ →* (U ≃ₗ[ℚ_[p]] U)) (res : H →ₗ[ℚ_[p]] U) (cor : U →ₗ[ℚ_[p]] H)
    (hr : ∀ b, res (down b) = up (r b)) (hc : ∀ b, cor (up b) = down (c b))
    (ha : ∀ x b, act x (up b) = up (a x b)) :
    (∀ y, res (cor y) = ∑ x : Δ, act x y) ∧
    (∀ y, cor (res y) = (Fintype.card Δ : ℚ_[p]) • y) := by
  have dH := katoClearRational23 down
  have dU := katoClearRational23 up

  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  constructor
  · intro y
    obtain ⟨n,b,hb⟩ := dU y
    apply (show Function.Injective (fun y : U => (p : ℚ_[p]) ^ n • y) from by
      intro a b e
      simpa only [inv_smul_smul₀ (pow_ne_zero n hp)] using
        congrArg (fun y : U => ((p : ℚ_[p]) ^ n)⁻¹ • y) e)
    dsimp only
    rw [← map_smul, ← map_smul, hb, hc, hr, tr, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun x _ => by rw [← map_smul, hb, ha])
  · intro y
    obtain ⟨n,b,hb⟩ := dH y
    apply (show Function.Injective (fun y : H => (p : ℚ_[p]) ^ n • y) from by
      intro a b e
      simpa only [inv_smul_smul₀ (pow_ne_zero n hp)] using
        congrArg (fun y : H => ((p : ℚ_[p]) ^ n)⁻¹ • y) e)
    dsimp only
    rw [← map_smul, ← map_smul, hb, hr, hc, deg, map_nsmul,
      smul_comm ((p : ℚ_[p]) ^ n), hb, Nat.cast_smul_eq_nsmul]

#print axioms katoClearRational23
#print axioms katoTraceRational23
end Q484.Signed



