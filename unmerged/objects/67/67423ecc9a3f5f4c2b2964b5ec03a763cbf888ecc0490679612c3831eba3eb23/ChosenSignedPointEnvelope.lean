import Q484.HeightFull.LongTorsionPoint
import Q484.Local.LiftBall
import Q484.HeightFull.DivisionIntegralSlope
import Q484.Local.LiftEnvelope
import Q484.Smooth.Principal

namespace Q484.Signed.Direct
open Q484.Height Q484.Local Q484.Smooth NumberField
variable {F G Y ι : Type} [Field F] [NumberField F] [AddCommGroup G]

theorem signed_point_envelope (z : Y → ι × Fin 3 → F) {den : ℕ} (hd : 0 < den)
    (h : ∀ y i, IsIntegral ℤ ((den:F)*z y (i,0)) ∧
      IsIntegral ℤ ((den:F)*z y (i,1)) ∧ IsIntegral ℤ ((den:F)*z y (i,2)))
    (B : ℝ) (hb : ∀ (σ : F →+* ℂ) y i, ‖σ (z y i)‖ ≤ B) :
    jointEnvelope (fun a => ∃ y i, z y i = a) (Real.log den + Real.log (max 1 B)) := by
  apply principal_joint_envelope _ den hd.ne' B
  · rintro _ ⟨y,⟨i,j⟩,rfl⟩
    apply idealClears_natCast
    fin_cases j
    · exact (h y i).1
    · exact (h y i).2.1
    · exact (h y i).2.2
  · rintro _ ⟨y,i,rfl⟩ σ
    exact hb σ y i

set_option maxHeartbeats 1600000 in
theorem signed_torsion_integral_of_x (N : ℕ) (hn : 0 < N)
    (x Y₀ b : G → F) (b₂ b₄ b₆ : F)
    (h₂ : IsIntegral ℤ b₂) (h₄ : IsIntegral ℤ b₄) (h₆ : IsIntegral ℤ b₆)
    (hx : ∀ Q, N • Q = 0 → Q ≠ 0 → IsIntegral ℤ ((N:F)^2*x Q))
    (curve : ∀ P, N • P = 0 → P ≠ 0 →
      Y₀ P ^ 2 = 4*x P^3+b₂*x P^2+2*b₄*x P+b₆)
    (neg : ∀ P, N • P = 0 → P ≠ 0 → b (-P) = -b P)
    (sq : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 →
      (b P + b Q - b (P+Q))^2 = (x P+b₂/12)+(x Q+b₂/12)+(x (P+Q)+b₂/12))
    (P : G) (ht : N • P = 0) (nz : P ≠ 0) :
    let D : ℕ := 12*N^4
    IsIntegral ℤ ((D:F)*(x P+b₂/12)) ∧ IsIntegral ℤ ((D:F)*Y₀ P) ∧ IsIntegral ℤ ((D:F)*b P) := by
  intro D
  have hnF : IsIntegral ℤ (N:F) := isIntegral_natCast _
  have h12 : IsIntegral ℤ (12:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 12)
  have hx' (Q : G) (hq : N • Q = 0) (nq : Q ≠ 0) : IsIntegral ℤ (((N^2:ℕ):F)*x Q) := by
    rw [Nat.cast_pow]; exact hx Q hq nq
  constructor
  · convert ((h12.mul (hnF.pow 2)).mul (hx P ht nz)).add ((hnF.pow 4).mul h₂) using 1
    simp only [D,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  constructor
  · convert h12.mul (division_ord_integral (N^2) _ _ _ _ _ (hx' P ht nz) h₂ h₄ h₆ (curve P ht nz)) using 1
    simp only [D,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht
  have ho := Nat.pos_of_dvd_of_pos hd hn
  have hne : addOrderOf P ≠ 1 := by
    intro e
    have h : (1:ℕ) • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq e)
    exact nz (by simpa using h)
  let n := addOrderOf P - 2
  have hn' : n + 2 = addOrderOf P := by unfold n; omega
  have hnz (k : ℕ) (hk : k ≤ n) : (k+1) • P ≠ 0 := by
    intro h
    have e := Nat.le_of_dvd (by omega : 0 < k+1) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
    omega
  have ht' (k : ℕ) : N • ((k+1) • P) = 0 := by rw [smul_comm,ht,smul_zero]
  have step (k : ℕ) (hk : k ≤ n) :
      IsIntegral ℤ (12*(N:F)^3*(((k:F)+1)*b P-b ((k+1) • P))) := by
    induction k with
    | zero => simp; exact isIntegral_zero
    | succ k ih =>
      have ha : (k+1) • P + P ≠ 0 := by rw [← succ_nsmul]; exact hnz _ hk
      have hs := sq _ _ (ht' k) ht (hnz k (by omega)) nz ha
      rw [← succ_nsmul] at hs
      have hi := division_slope_integral (N^2) N _ _ _ _ _ (hx' _ (ht' k) (hnz _ (by omega)))
        (hx _ ht nz) (hx' _ (ht' (k+1)) (hnz _ hk)) h₂ hs
      convert (ih (by omega)).add hi using 1
      rw [Nat.cast_succ,Nat.cast_pow]
      ring
  have en : (n+1) • P = -P := by
    rw [eq_neg_iff_add_eq_zero,← succ_nsmul,hn']
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
  have hs := step n le_rfl
  rw [en,neg P ht nz] at hs
  obtain ⟨m,hm⟩ := hd
  have he : (N:F) = ((n:F)+2)*m := by exact_mod_cast (show N = (n+2)*m by rw [hn',← hm])
  convert hs.mul (isIntegral_natCast m) using 1
  simp only [D,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [he]
  ring

set_option maxHeartbeats 1600000 in
theorem signed_torsion_integral (N : ℕ) (hn : 0 < N)
    (x Y₀ b : G → F) (b₂ b₄ b₆ : F) (Ψ : Polynomial F)
    (h₂ : IsIntegral ℤ b₂) (h₄ : IsIntegral ℤ b₄) (h₆ : IsIntegral ℤ b₆)
    (hΨ : ∀ i, IsIntegral ℤ (Ψ.coeff i)) (lead : Ψ.leadingCoeff = (N:F)^2)
    (root : ∀ P, N • P = 0 → P ≠ 0 → Ψ.eval (x P) = 0)
    (curve : ∀ P, N • P = 0 → P ≠ 0 →
      Y₀ P ^ 2 = 4*x P^3+b₂*x P^2+2*b₄*x P+b₆)
    (neg : ∀ P, N • P = 0 → P ≠ 0 → b (-P) = -b P)
    (sq : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 →
      (b P + b Q - b (P+Q))^2 = (x P+b₂/12)+(x Q+b₂/12)+(x (P+Q)+b₂/12))
    (P : G) (ht : N • P = 0) (nz : P ≠ 0) :
    let D : ℕ := 12*N^4
    IsIntegral ℤ ((D:F)*(x P+b₂/12)) ∧ IsIntegral ℤ ((D:F)*Y₀ P) ∧ IsIntegral ℤ ((D:F)*b P) := by
  refine signed_torsion_integral_of_x N hn x Y₀ b b₂ b₄ b₆ h₂ h₄ h₆ ?_ curve neg sq P ht nz
  intro Q hq nq
  rw [← lead]
  exact integral_leading_root _ _ hΨ (root Q hq nq)

#print axioms signed_torsion_integral_of_x
#print axioms signed_torsion_integral
#print axioms signed_point_envelope
open IsDedekindDomain Q484.Crystal
theorem signed_torsion_x_all_places
    (L : FinitePlace F → Type) [∀ v, NormedField (L v)] [∀ v, IsUltrametricDist (L v)]
    [∀ v, CharZero (L v)] [∀ v, DecidableEq (L v)]
    (W : ∀ v, WeierstrassCurve.Affine (L v))
    (a₁ : ∀ v, ‖(W v).a₁‖ ≤ 1) (a₂ : ∀ v, ‖(W v).a₂‖ ≤ 1)
    (a₃ : ∀ v, ‖(W v).a₃‖ ≤ 1) (a₄ : ∀ v, ‖(W v).a₄‖ ≤ 1)
    (a₆ : ∀ v, ‖(W v).a₆‖ ≤ 1)
    (emb : ∀ v, G →+ (W v).Point) (inj : ∀ v, Function.Injective (emb v))
    (M N : ℕ) (hn : 0 < N) (x : G → F)
    (bound : ∀ v : FinitePlace F, ∀ P ≠ 0, v (x P) ≤ (v (M:F))⁻¹ ^ 2 *
      ‖affineCoords (W v) (emb v P) false‖)
    (norm : ∀ v (n : ℕ), ‖(n:L v)‖ = v (n:F))
    (P : G) (ht : N • P = 0) (nz : P ≠ 0) :
    IsIntegral ℤ (((M*N:ℕ):F)^2*x P) := by
  have aux (v : FinitePlace F) : v (((M*N:ℕ):F)^2*x P) ≤ 1 := by
    have nonzero : emb v P ≠ 0 := fun he => nz (inj v (he.trans (map_zero _).symm))
    have h := torsion_long_bound (W v) (a₁ v) (a₂ v) (a₃ v) (a₄ v) (a₆ v) _
      nonzero N (by rw [← map_nsmul,ht,map_zero]) (Nat.cast_ne_zero.mpr hn.ne')
    rw [norm] at h
    rw [map_mul,map_pow,Nat.cast_mul,map_mul,mul_pow]
    refine (mul_le_mul_of_nonneg_left ((bound v P nz).trans
      (mul_le_mul_of_nonneg_left h (sq_nonneg _))) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
    rw [one_div,inv_pow,← mul_inv]
    by_cases hh : v (M:F)^2 * v (N:F)^2 = 0
    · rw [hh,zero_mul]; exact zero_le_one
    exact (mul_inv_cancel₀ hh).le
  apply integral_of_height_one_bounds
  intro w
  have h := aux (FinitePlace.mk w)
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
  exact (WithZeroMulInt.toNNReal_le_one_iff
    (HeightOneSpectrum.one_lt_absNorm_nnreal w)).mp (by exact_mod_cast h)

#print axioms signed_torsion_x_all_places
end Q484.Signed.Direct

