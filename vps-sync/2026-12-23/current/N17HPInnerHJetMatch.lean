import N17HPInnerExpWitness
import Q484.HeightFull.HJetMatch
import Q484.HeightDisk.TranslateJet
namespace Q484.Native1421
open Q484.HeightGrid Q484.HeightDisk
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type} [NormedField K] [CharZero K]
local notation "Pol" => MvPolynomial (Fin 3) K
private noncomputable def n17Conv (x y : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : K) * (x i * y (n-i))

private theorem n17Conv_succ (x y : ℕ → K) (n : ℕ) :
    n17Conv x y (n+1) = n17Conv (fun i => x (i+1)) y n + n17Conv x (fun i => y (i+1)) n := by
  unfold n17Conv
  rw [Finset.sum_range_succ' (fun i => ((n+1).choose i : K) * (x i * y (n+1-i)))]
  rw [Finset.sum_range_succ' (fun i => (n.choose i : K) * (x i * y (n-i+1)))]
  rw [show (∑ i ∈ Finset.range n, (n.choose (i+1) : K) * (x (i+1) * y (n-(i+1)+1))) =
      ∑ i ∈ Finset.range (n+1), (n.choose (i+1) : K) * (x (i+1) * y (n-(i+1)+1)) by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
          Nat.cast_zero, zero_mul, add_zero]]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, Nat.add_sub_add_right]
    by_cases h : i < n
    · rw [show n-(i+1)+1 = n-i by omega]
    · rw [Nat.choose_eq_zero_of_lt (show n < i+1 by omega), Nat.cast_zero, zero_mul, zero_mul]
  · simp

section
open MvPolynomial
variable (g : K) (x : Fin 3 → K)

private def jetAt17 (n : ℕ) : Pol →ₗ[K] K :=
  (aeval (R := K) x).toLinearMap.comp (((hpZ g).toLinearMap : Module.End K Pol) ^ n)

private theorem jetAt17_zero (P : Pol) : jetAt17 g x 0 P = eval x P := rfl

private theorem jetAt17_succ (P : Pol) (n : ℕ) :
    jetAt17 g x (n+1) P = jetAt17 g x n (hpZ g P) := by
  unfold jetAt17
  rw [pow_succ]
  rfl

private theorem jetAt17_mul (P Q : Pol) (n : ℕ) :
    jetAt17 g x n (P * Q) =
      n17Conv (fun i => jetAt17 g x i P) (fun i => jetAt17 g x i Q) n := by
  induction n generalizing P Q with
  | zero => simp [n17Conv,jetAt17_zero]
  | succ n ih =>
    rw [jetAt17_succ,hpZ_mul,map_add,mul_comm Q (hpZ g P),ih,ih,n17Conv_succ]
    simp only [jetAt17_succ]
    exact add_comm _ _

private theorem jetAt17_C (a : K) (n : ℕ) :
    jetAt17 g x n (C a) = if n = 0 then a else 0 := by
  cases n with
  | zero => simp [jetAt17_zero]
  | succ n => simp [jetAt17_succ,hpZ_apply]

private theorem jetAt17_spec :
    HJet (fun n => jetAt17 g x n (X 0)) (fun n => jetAt17 g x n (X 1))
      (fun n => jetAt17 g x n (X 2)) g := by
  constructor
  · intro n
    rw [jetAt17_succ,hpZ_X]
  · intro n
    have h6 : (6 : Pol) * X 0 ^ 2 = (6 : K) • (X 0 * X 0 : Pol) := by
      rw [MvPolynomial.smul_eq_C_mul,map_ofNat,pow_two]
    rw [jetAt17_succ,hpZ_Y,map_sub,h6,map_smul,smul_eq_mul,jetAt17_mul,jetAt17_C] <;> rfl
  · intro n
    rw [jetAt17_succ,hpZ_b]

theorem n17HPJetEval {U V B : ℕ → K} (h : HJet U V B g) (n : ℕ) :
    eval ![U 0,V 0,B 0] (hpXDeriv g n) = U n := by
  let y := ![U 0,V 0,B 0]
  have he (j : Fin 3) : jetAt17 g y 0 (X j) = y j := by rw [jetAt17_zero,eval_X]
  have hu := ((jetAt17_spec g y).uniq h (he 0) (he 1) (he 2) n).1
  rw [hpXDeriv_iter]
  unfold jetAt17 at hu
  rw [LinearMap.comp_apply,Module.End.pow_apply] at hu
  exact hu
end

open PowerSeries Finset
variable {g : K} {U V B : ℕ → K}

theorem n17HPInnerHJetMatch (h : HJet U V B g) :
    n17Inner g ![U 0,V 0,B 0] = hJetKernel U (B 0) := by
  ext n
  rw [n17Inner,hJetKernel,coeff_mk,coeff_mk]
  match n with
  | 0 => exact map_zero (MvPolynomial.eval ![U 0,V 0,B 0])
  | 1 => simp [hpInner146]
  | m+2 =>
    simp only [hpInner146,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,
      map_neg,n17HPJetEval g h,div_eq_mul_inv]
    ring

theorem n17HPJetWitness (h : HJet U V B g) (S : PowerSeries K) (hs : constantCoeff S = 1) :
    let A := hJetKernel U (B 0)
    ∃ E : PowerSeries K, E = n17Exp (n17Inner g ![U 0,V 0,B 0]) ∧ E = hExpSeries A ∧
      constantCoeff E = 1 ∧ n17Rec A E ∧
      (∀ Y : PowerSeries K, constantCoeff Y = 1 → n17Rec A Y → Y = E) ∧
      coeff 1 E = -B 0 ∧ 2 * coeff 2 E = (B 0)^2 - U 0 ∧
      IsUnit (S * E) ∧ S * E * (S * E)⁻¹ = 1 ∧
      constantCoeff ((S * E)⁻¹) = 1 ∧
      ∀ n : ℕ, coeff (n+1) ((S * E)⁻¹) =
        -(∑ z ∈ antidiagonal (n+1),
          if z.2 < n+1 then coeff z.1 (S * E) * coeff z.2 ((S * E)⁻¹) else 0) := by
  intro A
  obtain ⟨E,he,hc,hr,hu,h1,h2,rest⟩ := n17HPInnerExpWitness g ![U 0,V 0,B 0] S hs
  have eq := n17HPInnerHJetMatch h
  rw [eq] at hr hu
  exact ⟨E,he,he.trans ((congrArg n17Exp eq).trans (n17Exp_normed A)),hc,hr,hu,h1,h2,rest⟩

theorem n17HPTranslatedMatch [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {u v : K} (jet : HJet U V B g)
    (hx : ‖U 0‖ ≤ (p : ℝ)^3) (hy : ‖V 0‖ ≤ ((p : ℝ)^3)^2)
    (hb : ‖B 0‖ ≤ (p : ℝ)^3) (hg : ‖g / 2‖ ≤ ((p : ℝ)^3)^3)
    (hu : ‖u‖ ≤ ((p : ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p : ℝ)^6)⁻¹) :
    let x := ![jetShift U u 0,jetShift V u 0,jetShiftB B u v 0]
    HJet (jetShift U u) (jetShift V u) (jetShiftB B u v) g ∧
    (∀ n, MvPolynomial.eval x (hpXDeriv g n) = jetShift U u n) ∧
    n17Exp (n17Inner g x) = hExpSeries (hJetKernel (jetShift U u) (jetShiftB B u v 0)) := by
  intro x
  have h := (translateJet p jet hx hy hb hg hu hv).1
  exact ⟨h,n17HPJetEval g h,(congrArg n17Exp (n17HPInnerHJetMatch h)).trans (n17Exp_normed _)⟩

#print axioms n17HPJetEval
#print axioms n17HPInnerHJetMatch
#print axioms n17HPJetWitness
#print axioms n17HPTranslatedMatch
end
end Q484.Native1421
