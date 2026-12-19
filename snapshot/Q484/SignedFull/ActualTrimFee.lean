import Q484.Scales.Simultaneous
import Q484.Scales.TensorBudget
import Q484.Local.WaveShear
import Q484.Smooth.MultiJet

namespace Q484.Signed
open Q484.Smooth Q484.Scales Q484.Local Filter
set_option maxHeartbeats 2000000

theorem actualDeletedRows {I W S : Type} [Fintype I] {N : ℕ} (d J C : ℕ)
    (except : W → S → Finset I)
    (hn : 0 < N) (h : ∀ v u, (except v u).card * N^2 ≤ C * Nat.card I)
    (R : ℝ) (hR : 0 < R) (hN : (C:ℝ)*R^31 ≤ (N:ℝ)^2) :
    let Y := JetIndex d J × I
    let deleted := ⌊(Fintype.card Y:ℝ)/R^31⌋₊
    (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
    (deleted:ℝ)*R^31 ≤ Fintype.card Y := by
  intro Y deleted
  constructor
  · intro v u
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0 < R^31)).mpr
    have he := h v u
    rw [Nat.card_eq_fintype_card] at he
    by_cases hC : C = 0
    · have hz : (except v u).card = 0 := by
        rw [hC,zero_mul] at he
        exact (Nat.eq_zero_of_le_zero he |> Nat.mul_eq_zero.mp).resolve_right (pow_pos hn 2).ne'
      simp [hz]
    have hC' : 0 < (C:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
    have hh : ((except v u).card:ℝ)*(N:ℝ)^2 ≤ (C:ℝ)*Fintype.card I := by exact_mod_cast he
    have hi : ((except v u).card:ℝ)*R^31 ≤ Fintype.card I := by
      apply le_of_mul_le_mul_left _ hC'
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hN (by positivity)).trans hh
    unfold Y
    rw [Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  · exact (le_div_iff₀ (by positivity : 0 < R^31)).mp (Nat.floor_le (by positivity))

theorem actualDeletedScale (C : ℕ) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, (C:ℝ)*smoothR m^31 ≤ ((m^k:ℕ):ℝ)^2 := by
  filter_upwards [simultaneous_small (by norm_num : (0:ℝ) < 1) C 1,
    smooth_top.eventually (eventually_ge_atTop 1)] with m hs hr
  simp only [pow_one,Real.rpow_one,Nat.cast_mul,Nat.cast_pow] at hs
  have h₁ : smoothR m^31 ≤ (⌈smoothR m^31⌉₊:ℝ)^2 :=
    (Nat.le_ceil _).trans (by
      have h : 1 ≤ (⌈smoothR m^31⌉₊:ℝ) := (one_le_pow₀ hr).trans (Nat.le_ceil _)
      nlinarith)
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg C)).trans (hs.le.trans ?_)
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr ((Nat.le_self_pow hk.ne' m).trans (Nat.le_self_pow (by decide) _))

theorem actualTrimFee {F Y : Type} [Field F] [Fintype Y] [DecidableEq Y]
    {c deleted : ℕ} {R : ℝ} (hR : 0 < R)
    (T U : Matrix Y Y F) (π : Equiv.Perm Y)
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(c:ℝ)))
    (hu : ((1-U).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(c:ℝ)))
    (hd : (deleted:ℝ)*R^31 ≤ Fintype.card Y)
    (H N b₀ len rank : ℕ) (ρ x : ℝ) (hx : 1 ≤ x^3) :
    let rc := (1-waveShear π T).rank
    let rl := deleted + (1-U).rank + rc
    let base := ⌊((H*N^b₀ : ℕ):ℝ) / ρ^3⌋₊
    let extra := ⌊(Fintype.card Y:ℝ)*(1+6*(c:ℝ))/R^31⌋₊
    let fee := len*(base + extra)
    len*(base+rc+rl) ≤ fee ∧
    ((rank + (waveIndices x).card*(fee+fee):ℕ):ℝ) ≤ (rank:ℝ)+4*x^3*fee := by
  intro rc rl base extra fee
  have he : 1-waveShear π T = (1-T).submatrix π π := by
    ext i j : 1
    simp only [waveShear,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq]
  have hr : rc = (1-T).rank := by unfold rc; rw [he,Matrix.rank_submatrix]
  have hsum : rc+rl ≤ extra := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0 < R^31)).mpr
    unfold rl
    rw [hr]
    simp only [Nat.cast_add]
    linarith only [ht,hu,hd]
  constructor
  · rw [add_assoc]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hsum _)
  · simp only [Nat.cast_add,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right (grid_wave_card hx) (Nat.cast_nonneg (α := ℝ) fee)]

end Q484.Signed
