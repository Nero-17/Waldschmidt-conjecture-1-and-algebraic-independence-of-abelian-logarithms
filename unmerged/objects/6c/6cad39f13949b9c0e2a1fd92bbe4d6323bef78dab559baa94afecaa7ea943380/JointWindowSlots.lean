import Q484.Stopping.IndexCard

namespace Q484.CrystalFull
open scoped Classical

theorem joint_slot_count {η σ : Type} [Fintype η] {N m n : ℕ} [NeZero N]
    (S : AddSubgroup (η → ZMod N)) [Fintype S] (full : Finset σ)
    (hi : S.index = m) (hn : n = Fintype.card η * full.card) :
    Fintype.card (↥full → Fin m × Multiplicative S) = Fintype.card (Fin n → Fin N) := by
  have hc := Q484.Stopping.index_card_multiplicative S m hi
  rw [Fintype.card_congr (Multiplicative.toAdd :
    Multiplicative (η → ZMod N) ≃ (η → ZMod N)), Fintype.card_fun, ZMod.card] at hc
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    ← hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hn, pow_mul]

theorem joint_slot_loss {H L slots M a b c r N : ℕ}
    (hM : M = H*slots) (hL : slots = L) :
    H*(L*a+(slots-L)*N)+b*(M*c)+r = M*(a+b*c)+r := by
  rw [hM,hL,Nat.sub_self]
  ring

/-- At tolerance below half the ambient dimension, an injection of coordinates
must use the entire coordinate set. -/
theorem joint_slot_necessary {H N n q a other : ℕ} {ρ : ℝ}
    (hN : 2 ≤ N) (hn : n ≤ q) (hρ : 2*ρ < ((H*N^q:ℕ):ℝ))
    (loss : ((H*(N^n*a+(N^q-N^n)*N)+other:ℕ):ℝ) ≤ ρ*N) :
    n = q := by
  by_contra hne
  have hpow : N^n*2 ≤ N^q := by
    refine (Nat.mul_le_mul_left _ hN).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hhalf : N^q ≤ 2*(N^q-N^n) := by omega
  have hlow : H*N^q*N ≤ 2*(H*(N^n*a+(N^q-N^n)*N)+other) := by
    have h := Nat.mul_le_mul_right N (Nat.mul_le_mul_left H hhalf)
    nlinarith only [h, Nat.zero_le other, Nat.zero_le (H*(N^n*a))]
  have hreal := (Nat.cast_le (α := ℝ)).mpr hlow
  rw [Nat.cast_mul (H*N^q) N, Nat.cast_mul 2, Nat.cast_ofNat] at hreal
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  linarith only [hreal, loss, mul_lt_mul_of_pos_right hρ hp]

theorem joint_key_necessary {η σ κ : Type} [Fintype η] [Fintype κ]
    {N m n k H other : ℕ} [NeZero N] {ρ : ℝ}
    (S : AddSubgroup (η → ZMod N)) [Fintype S] (full : Finset σ)
    (hi : S.index = m) (hN : 2 ≤ N) (key : Fin n ↪ (Fin k → κ))
    (coord : Fin n ↪ ↥full × η) (u : ℤ)
    (hρ : 2*ρ < ((H*Fintype.card (↥full → Fin m × Multiplicative S):ℕ):ℝ))
    (loss : ((H*(Fintype.card (Fin n → Fin N)*u.natAbs+
      (Fintype.card (↥full → Fin m × Multiplicative S)-Fintype.card (Fin n → Fin N))*N)
      +other:ℕ):ℝ) ≤ ρ*N) :
    n = Fintype.card η * full.card ∧ Fintype.card η * full.card ≤ Fintype.card κ ^ k := by
  have hn := Fintype.card_le_of_injective coord coord.injective
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,mul_comm] at hn
  rw [joint_slot_count S full hi rfl] at hρ loss
  simp only [Fintype.card_fun,Fintype.card_fin] at hρ loss
  have he := joint_slot_necessary hN hn hρ loss
  refine ⟨he,?_⟩
  have hk := Fintype.card_le_of_injective key key.injective
  simpa only [Fintype.card_fun,Fintype.card_fin,he] using hk

end Q484.CrystalFull

