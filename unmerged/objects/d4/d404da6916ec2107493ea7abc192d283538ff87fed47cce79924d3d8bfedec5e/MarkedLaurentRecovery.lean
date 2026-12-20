import Q484.HeightComplex.MarkedNegativeCoeff
namespace Q484.Height.FW
open Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {P : Periods} {S : Finset ℂ} {L : ℂ → ℂ} {r B : ℝ}

def highPrincipal (P : Periods) (S : Finset ℂ) (a : ℂ → ℕ → ℂ) (z : ℂ) (n : ℕ) :=
  ∑ u ∈ S, a u (n+1) * poleTerm P u (n+1) z

def recoveryCoeff (P : Periods) (S : Finset ℂ) (a : ℂ → ℕ → ℂ) (b : ℂ) : Index → ℂ
  | none => b - ∑ u ∈ S.erase 0, a u 0 * zeta P u
  | some (u,j) => a u j

theorem recovery_partial (a : ℂ → ℕ → ℂ) (b z : ℂ) (h0 : 0 ∈ S)
    (ha : (∑ u ∈ S, a u 0) = 0) (n : ℕ) :
    partialLaurent P S (recoveryCoeff P S a b) z (n+1) =
      (b + ∑ u ∈ S, a u 0 * zeta P (z-u)) +
        ∑ j ∈ Finset.range n, highPrincipal P S a z j := by
  induction n with
  | zero =>
    rw [partialLaurent_first,Finset.sum_range_zero,add_zero,
      ← Finset.add_sum_erase S (fun u => a u 0 * zeta P (z-u)) h0]
    rw [← Finset.add_sum_erase S (fun u => a u 0) h0] at ha
    simp [poleTerm,normalized,order,seed,recoveryCoeff,mul_add,mul_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
    linear_combination -zeta P z * ha
  | succ n ih =>
    have step := partialLaurent_step (P:=P) (S:=S) (c:=recoveryCoeff P S a b)
      (z:=z) (M:=n+1) (by omega)
    rw [← sub_add_cancel (partialLaurent P S (recoveryCoeff P S a b) z (n+1+1))
      (partialLaurent P S (recoveryCoeff P S a b) z (n+1)), step, ih,
      Finset.sum_range_succ]
    unfold highPrincipal
    simp only [recoveryCoeff]
    abel


theorem laurentExpansion_of_contour
    (contour : ∀ L r B, Hyp P S L r B →
      (∑ u ∈ S, negativeCoeff L r u 0) = 0 ∧
      ∀ z w, away P S (4*r) z → away P S (4*r) w →
        L z - L w = ∑ u ∈ S, (laurentCircle P L r u z - laurentCircle P L r u w))
    (series : ∀ L r B, Hyp P S L r B → ∀ u ∈ S, ∀ z, away P S (4*r) z →
      Tendsto (fun N => ∑ n ∈ Finset.range N, negativeCoeff L r u (n+1) * poleTerm P u (n+1) z) atTop
        (𝓝 (laurentCircle P L r u z - negativeCoeff L r u 0 * zeta P (z-u)))) :
    LaurentExpansion P S := by
  intro L r B hyp _
  obtain ⟨ha,hb⟩ := contour L r B hyp
  by_cases h : ∃ w, away P S (4*r) w
  · obtain ⟨w,hw⟩ := h
    let b := L w - ∑ u ∈ S, laurentCircle P L r u w
    refine ⟨recoveryCoeff P S (negativeCoeff L r) b,negativeCoeff_bound hyp,?_⟩
    intro z hz
    have e := hb z w hz hw
    rw [Finset.sum_sub_distrib] at e
    have hc : Tendsto (fun N => ∑ j ∈ Finset.range N, highPrincipal P S (negativeCoeff L r) z j)
        atTop (𝓝 (∑ u ∈ S, (laurentCircle P L r u z - negativeCoeff L r u 0 * zeta P (z-u)))) := by
      unfold highPrincipal
      simp_rw [Finset.sum_comm (s := Finset.range _) (t := S)]
      exact tendsto_finsetSum _ fun u hu => series L r B hyp u hu z hz
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [recovery_partial _ _ _ hyp.origin ha]
    have t := hc.const_add
      (b + ∑ u ∈ S, negativeCoeff L r u 0 * zeta P (z-u))
    rw [Finset.sum_sub_distrib] at t
    convert t using 2
    unfold b
    linear_combination e
  · exact ⟨fun _ => 0,fun u hu j => by
      rw [norm_zero]; exact mul_nonneg (by linarith) (pow_nonneg hyp.small.1.le _),
      fun z hz => (h ⟨z,hz⟩).elim⟩
#print axioms laurentExpansion_of_contour
end
end Q484.Height.FW
