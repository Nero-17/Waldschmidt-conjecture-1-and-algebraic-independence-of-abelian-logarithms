import Q484.Signed.ElementaryCharacteristic

namespace Q484.Signed

private theorem katoCyclicKill32 {R : Type*} [CommRing R] (a : R)
    (x : R ⧸ Ideal.span {a}) : a • x = 0 := by
  rw [Algebra.smul_def]
  have hz : algebraMap R (R ⧸ Ideal.span {a}) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a))
  rw [hz, zero_mul]

set_option maxHeartbeats 1600000 in
theorem katoModelKill32 {p : ℕ} [Fact p.Prime] {D : Type}
    [AddCommGroup D] [Module ℤ_[p] D] [Module (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D] {E : Module.End ℤ_[p] D}
    {ξ : PowerSeries ℤ_[p]} (model : ElementaryModel p E ξ) : ∀ x : D, ξ • x = 0 := by
  induction model with
  | primary E hE n e =>
    intro x
    apply e.injective
    rw [map_smul, map_zero, map_natCast]
    funext i
    have le := Finset.single_le_sum (f := n) (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le le
    rw [Pi.smul_apply, Pi.zero_apply, hk, pow_add, mul_comm, mul_smul, katoCyclicKill32, smul_zero]
  | distinguished hf E R e hE hR tail ih =>
    intro x
    apply e.injective
    rw [map_smul, map_zero]
    apply Prod.ext
    · rw [Prod.smul_fst, Prod.fst_zero, mul_comm, mul_smul, katoCyclicKill32, smul_zero]
    · rw [Prod.smul_snd, Prod.snd_zero, mul_smul, ih, smul_zero]

theorem katoStrictTorsion32 {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] {g : PowerSeries ℤ_[p]}
    (lenG : HasElementaryCharacteristic M g) : Module.IsTorsion (PowerSeries ℤ_[p]) M := by
  cases lenG with
  | @of_model D _ _ _ _ f R ξ hk hc model hg =>
    intro x
    let y : LinearMap.ker f := ⟨ξ • x, by rw [LinearMap.mem_ker, map_smul, katoModelKill32 model]⟩
    have hn : (Nat.card (LinearMap.ker f) : PowerSeries ℤ_[p]) ≠ 0 :=
      by
        intro hz
        have h : (Nat.card (LinearMap.ker f) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        exact h (by simpa using congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) hz)
    refine ⟨⟨(Nat.card (LinearMap.ker f) : PowerSeries ℤ_[p]) * ξ,
      mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hn model.localCharacteristic.1)⟩, ?_⟩
    change ((Nat.card (LinearMap.ker f) : PowerSeries ℤ_[p]) * ξ) • x = 0
    rw [mul_smul, Nat.cast_smul_eq_nsmul]
    exact congrArg Subtype.val (show Nat.card (LinearMap.ker f) • y = 0 from card_nsmul_eq_zero')

#print axioms katoStrictTorsion32
end Q484.Signed
