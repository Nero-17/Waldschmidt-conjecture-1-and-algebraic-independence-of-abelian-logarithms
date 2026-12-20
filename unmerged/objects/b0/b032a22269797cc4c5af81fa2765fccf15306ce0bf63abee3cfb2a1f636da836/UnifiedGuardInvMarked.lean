import Q484.SignedDirection.UnifiedGuardInvTotal
import Q484.JointCrystal.Entry75JinMarkedCut
namespace Q484.HeightGrid
open Q484.HeightDisk Q484.Tensor MvPolynomial
variable {K L V : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2400000

theorem unifiedGuardInvMarked (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (x y b g₂ s : K) (i : V) (pt : V → L) (cut : ℕ)
    (hx : ‖g x‖ ≤ (p:ℝ)^3) (hy : ‖g y‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖g b‖ ≤ (p:ℝ)^3) (hg : ‖g g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (c : K) (hc : g c ≠ 0) (hs : ‖g c‖ ≤ ((p:ℝ)^5)⁻¹)
    (hq : ‖g s * pt i‖ ≤ ((p:ℝ)^6)⁻¹) :
    let Q := fun j : Fin (cut+1) => jinMarkedLayer p x y b g₂ s i j.val
    (unifiedInvTotal p c Q).totalDegree ≤ cut ∧
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (jetShift (initialX (g x) (g y) (g b) (g g₂)) (g s * pt i) 0 - (g c)⁻¹)⁻¹
      (eval pt (MvPolynomial.map g (unifiedInvTotal p c Q))) := by
  intro Q
  constructor
  · apply unifiedInvTotal_degree
    intro j
    unfold Q jinMarkedLayer
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_pow _ _).trans ?_
    have hdeg : (C s * X i : MvPolynomial V K).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp)
    simpa [mul_comm] using Nat.mul_le_mul_right j.val hdeg
  obtain ⟨a,ax,ay,ab⟩ := initial_spec x y b g₂
  obtain ⟨d,dx,dy,db⟩ := initial_spec (g x) (g y) (g b) (g g₂)
  have eq (j : ℕ) : g (initialX x y b g₂ j) = initialX (g x) (g y) (g b) (g g₂) j :=
    ((a.transport g).uniq d (by simp [ax,dx]) (by simp [ay,dy]) (by simp [ab,db]) j).1
  let φ := (eval pt).comp (MvPolynomial.map g)
  let A := jinMarkedLayer p x y b g₂ s i
  let r := ((p:ℝ)^2)⁻¹
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))
  have h3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1.le
  have hnorm : ‖(p:L)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap', Padic.norm_p]
  have ev (j : ℕ) : φ (A j) = (p:L)^3 *
      (initialX (g x) (g y) (g b) (g g₂) j / (j.factorial:L) * (g s * pt i)^j) := by
    simp [φ,A,jinMarkedLayer,eq,mul_assoc]
  have bound (j : ℕ) : ‖φ (A j)‖ ≤ 1 * r^j := by
    have bh := (d.bound h3 (by rw [dx]; exact hx) (by rw [dy]; exact hy) (by rw [db]; exact hb) hg j).1
    have dh := hJet_div_bound _ j 1 h3 bh (inv_pos.mpr hp0) (hJet_factorial p L)
    rw [ev,norm_mul,norm_pow,hnorm,norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul dh (pow_le_pow_left₀ (norm_nonneg _) hq j)
      (by positivity) (by positivity)) (by positivity)).trans ?_
    rw [mul_assoc,← mul_pow,← mul_assoc,pow_one,← mul_pow,inv_mul_cancel₀ hp0.ne',one_pow]
    have er : (p:ℝ)^3 / (p:ℝ)⁻¹ * ((p:ℝ)^6)⁻¹ = r := by unfold r; field_simp
    rw [er]
  refine unifiedGuardInvTotal p g pt cut c Q _ hc hs ?_ ?_
  · intro j
    have bj := bound j.val
    rw [one_mul] at bj
    exact bj
  · unfold Q
    rw [Fin.sum_univ_eq_sum_range]
    exact entry75JinMarkedCut p g x y b g₂ s i pt cut hx hy hb hg hq
#print axioms unifiedGuardInvMarked
end Q484.HeightGrid
