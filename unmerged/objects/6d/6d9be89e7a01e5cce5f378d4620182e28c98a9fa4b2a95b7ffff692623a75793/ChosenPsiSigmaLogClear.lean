import Q484.HeightFull.ChosenPsiJetClear
import Q484.HeightDisk.SigmaLog
namespace Q484.Signed.Direct.psiJetClear
open PowerSeries
variable {K : Type} [Field K] {S : Subring K} {b d : ℕ} {x y : PowerSeries K}

theorem double_primitive (hx : psiJetClear S b (d+1) x)
    (h0 : coeff 0 y = 0) (h1 : coeff 1 y = 0)
    (h : ∀ n : ℕ, (((n+2:ℕ):K)*((n+1:ℕ):K))*coeff (n+2) y = coeff n x) :
    psiJetClear S b (d+1) y := by
  intro k
  match k with
  | 0 => rw [h0,mul_zero]; exact S.zero_mem
  | 1 => rw [h1,mul_zero]; exact S.zero_mem
  | n+2 =>
    have hm := S.mul_mem (S.pow_mem (nat_mem S b) 2)
      (S.mul_mem (S.pow_mem (S.mul_mem (nat_mem S (n+2)) (nat_mem S (n+1))) d) (hx n))
    rw [← h n] at hm
    convert hm using 1
    rw [Nat.factorial_succ (n+1), Nat.factorial_succ n,Nat.cast_mul,Nat.cast_mul,
      pow_add (b:K) n 2,pow_succ _ d,pow_succ _ d]
    simp only [mul_pow]
    ring

theorem scaled_double_primitive (hx : psiJetClear S b d x)
    (h0 : coeff 0 y = 0) (h1 : coeff 1 y = 0)
    (h : ∀ n : ℕ, (((n+2:ℕ):K)*((n+1:ℕ):K))*coeff (n+2) y = -coeff (n+2) x) :
    psiJetClear S b (d+1) y := by
  intro k
  match k with
  | 0 => rw [h0,mul_zero]; exact S.zero_mem
  | 1 => rw [h1,mul_zero]; exact S.zero_mem
  | n+2 =>
    have hm := S.mul_mem (nat_mem S n.factorial) (hx.neg (n+2))
    rw [map_neg,← h n] at hm
    convert hm using 1
    rw [pow_succ _ d, Nat.factorial_succ (n+1), Nat.factorial_succ n,Nat.cast_mul,Nat.cast_mul]
    ring

theorem sigmaLog {L : Type} [NormedField L] [CharZero L] {A : Subring L} {F : PowerSeries L}
    (hx : psiJetClear A b d F) :
    psiJetClear A b (d+1) (Q484.HeightDisk.sigmaLog F) := by
  apply scaled_double_primitive hx _ (Q484.HeightDisk.sigmaLog_linear F)
  · intro n
    rw [Q484.HeightDisk.sigmaLog_coeff, mul_div_cancel₀ _ (mul_ne_zero
      (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)))]
  · rw [coeff_zero_eq_constantCoeff,Q484.HeightDisk.sigmaLog_constantCoeff]
#print axioms double_primitive
#print axioms scaled_double_primitive
#print axioms sigmaLog
end Q484.Signed.Direct.psiJetClear
