import Q484.Katz.Entry77JetTargetField
import Q484.CrystalFull.JetHeightCentral
import Q484.Readout.FlowMass
namespace Q484.Katz
open MvPolynomial Q484.CrystalFull Q484.Readout Q484.Mixed Q484.PositiveSection
open scoped Classical
set_option maxHeartbeats 3000000
variable {F I : Type} [Field F] [CharZero F] [Fintype I] {d : ℕ}

theorem entry77JetDenWord (A : Subring F)
    (W : Fin d → I → MvPolynomial I F) (p : MvPolynomial I F)
    (b s e : ℕ) (hp : C (b:F)*p ∈ jetIntegral _ A)
    (hw : ∀ i j, C (s:F)*W i j ∈ jetIntegral _ A)
    (he : ∀ i j, (W i j).totalDegree ≤ e) (n : ℕ) (a : Fin n → Fin d) :
    let Q := wordDeriv (fun i q => ∑ j, W i j * pderiv j q) a p
    C ((b*s^n:ℕ):F)*Q ∈ jetIntegral _ A ∧ Q.totalDegree ≤ p.totalDegree+n*e := by
  induction n with
  | zero => simpa [wordDeriv] using hp
  | succ n ih =>
    obtain ⟨h,hdeg⟩ := ih (Fin.init a)
    let Q := wordDeriv (fun i q => ∑ j, W i j * pderiv j q) (Fin.init a) p
    rw [← Fin.snoc_init_self a,wordDeriv_snoc]
    constructor
    · rw [pow_succ, ← mul_assoc, Nat.cast_mul, map_mul, Finset.mul_sum]
      refine (jetIntegral _ A).sum_mem fun j _ => ?_
      have hd := jetIntegral_deriv A (pderiv j) 1 (fun t => by
        simp [pderiv_X,Pi.single_apply]; split <;> simp) _ h
      have hc : pderiv j (C ((b*s^n:ℕ):F)) = 0 := pderiv_C _ _
      rw [map_one,one_mul,Derivation.leibniz,hc,smul_zero,add_zero,smul_eq_mul] at hd
      rw [mul_mul_mul_comm,mul_left_comm]
      convert (jetIntegral _ A).mul_mem (hw _ j) hd using 1 <;> ring
    · apply totalDegree_finsetSum_le
      intro j _
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add (he _ j)
        ((flowDegree_partial _ _).trans hdeg)).trans ?_)
      rw [Nat.succ_mul]
      omega

theorem entry77JetDenMixed (A : Subring F)
    (W : Fin d → I → MvPolynomial I F) (p : MvPolynomial I F)
    (b s e J : ℕ) (hp : C (b:F)*p ∈ jetIntegral _ A)
    (hw : ∀ i j, C (s:F)*W i j ∈ jetIntegral _ A)
    (he : ∀ i j, (W i j).totalDegree ≤ e) (k : Fin d → ℕ) (hk : ∑ i,k i ≤ J) :
    let Q := mixedJetPoly W (fun _ : Unit => p) () k
    C ((b*s^J*J.factorial:ℕ):F)*Q ∈ jetIntegral _ A ∧ Q.totalDegree ≤ p.totalDegree+J*e := by
  let n := ∑ i,k i
  have hn : n ≤ J := hk
  obtain ⟨r,hr⟩ : b*s^n*n.factorial ∣ b*s^J*J.factorial :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul_left b (pow_dvd_pow s hn)) (Nat.factorial_dvd_factorial hn)
  have hnz : (n.factorial:F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  unfold mixedJetPoly zeroWordSum wordCoefficient
  constructor
  · rw [Finset.mul_sum]
    refine (jetIntegral _ A).sum_mem fun a _ => ?_
    split
    · have h := (entry77JetDenWord A W p b s e hp hw he n a).1
      rw [hr,Nat.cast_mul,Nat.cast_mul,map_mul,map_mul]
      have eq : C ((n.factorial:F)) * C ((n.factorial:F)⁻¹) = (1:MvPolynomial I F) := by
        rw [← map_mul,mul_inv_cancel₀ hnz,map_one]
      convert (jetIntegral _ A).mul_mem (jetIntegral_C A (jet_nat_mem A r)) h using 1
      conv_rhs => lhs; rw [← one_mul (C (r:F)),← eq]
      ring
    · rw [mul_zero]; exact (jetIntegral _ A).zero_mem
  · apply totalDegree_finsetSum_le
    intro a _
    split
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C,zero_add]
      exact (entry77JetDenWord A W p b s e hp hw he n a).2.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right e hn) _)
    · simp
#print axioms entry77JetDenMixed
end Q484.Katz
