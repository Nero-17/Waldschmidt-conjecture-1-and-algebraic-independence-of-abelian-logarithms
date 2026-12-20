import Q484.HeightFull.LongShiftLabel
import Q484.HeightFull.HJetMatch
import Q484.HeightGrid.JetTail
import Q484.Tensor.LocalPath
namespace Q484.HeightGrid
open Q484.HeightDisk Q484.Tensor MvPolynomial
variable {K L V : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2400000
noncomputable def jinCoordinateLayer (p d : ℕ) (x : ℕ → K) (s : K) (i : V) (j : ℕ) : MvPolynomial V K :=
  C (((p:K)^3)^d * (x j / (j.factorial:K))) * (C s * X i)^j

theorem entry75JinCoordinateCut (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (d : ℕ) (x : ℕ → K) (y : ℕ → L) (s : K) (i : V) (pt : V → L) (cut : ℕ)
    (eq : ∀ j, g (x j) = y j) (bh : ∀ j, ‖y j‖ ≤ ((p:ℝ)^3)^(j+d))
    (hq : ‖g s * pt i‖ ≤ ((p:ℝ)^6)⁻¹) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (((p:L)^3)^d * jetShift y (g s * pt i) 0)
      (eval pt (MvPolynomial.map g (jetCut (jinCoordinateLayer p d x s i) cut))) := by
  let φ := (eval pt).comp (MvPolynomial.map g)
  let A := jinCoordinateLayer p d x s i
  let r := ((p:ℝ)^2)⁻¹
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))
  have h3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1.le
  have hnorm : ‖(p:L)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap', Padic.norm_p]
  have ev (j : ℕ) : φ (A j) = ((p:L)^3)^d *
      (y j / (j.factorial:L) * (g s * pt i)^j) := by
    simp [φ,A,jinCoordinateLayer,eq,mul_assoc]
  have bound (j : ℕ) : ‖φ (A j)‖ ≤ 1 * r^j := by
    have dh := hJet_div_bound _ j d h3 (bh j) (inv_pos.mpr hp0) (hJet_factorial p L)
    rw [ev,norm_mul,norm_pow,norm_pow,hnorm,norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul dh (pow_le_pow_left₀ (norm_nonneg _) hq j)
      (by positivity) (by positivity)) (by positivity)).trans ?_
    rw [mul_assoc,← mul_pow,← mul_assoc,← mul_pow,← mul_pow,inv_mul_cancel₀ hp0.ne',one_pow]
    have er : (p:ℝ)^3 / (p:ℝ)⁻¹ * ((p:ℝ)^6)⁻¹ = r := by unfold r; field_simp
    rw [er,one_pow]
  have hs := ((summable_geometric_of_lt_one hr hr1).mul_left 1).of_norm_bounded bound
  have sum := hs.hasSum
  rw [show (∑' j, φ (A j)) = ((p:L)^3)^d * jetShift (y) (g s * pt i) 0 by
    simp only [ev,jetShift,zero_add,tsum_mul_left]] at sum
  obtain ⟨he,hu⟩ := jetCut_error IsUltrametricDist.norm_add_le_max A φ cut 1 r zero_le_one hr hr1.le bound _ sum
  rw [one_mul] at he
  refine ⟨hu,?_,he⟩
  exact (show ∀ a b : L, ‖a‖ ≤ 1 → ‖a-b‖ ≤ r^(cut+1) → ‖b‖ ≤ 1 from by
    intro a b ha hab
    have h := IsUltrametricDist.norm_add_le_max a (-(a-b))
    rw [norm_neg,← sub_eq_add_neg,sub_sub_cancel] at h
    exact h.trans (max_le ha (hab.trans (pow_le_one₀ hr hr1.le)))) _ _ hu he
theorem entry75JinYCut (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (x y b g₂ s : K) (i : V) (pt : V → L) (cut : ℕ)
    (hx : ‖g x‖ ≤ (p:ℝ)^3) (hy : ‖g y‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖g b‖ ≤ (p:ℝ)^3) (hg : ‖g g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hq : ‖g s * pt i‖ ≤ ((p:ℝ)^6)⁻¹) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (((p:L)^3)^2 * jetShift (initialY (g x) (g y) (g b) (g g₂)) (g s * pt i) 0)
      (eval pt (MvPolynomial.map g (jetCut (jinCoordinateLayer p 2 (initialY x y b g₂) s i) cut))) := by
  obtain ⟨a,ax,ay,ab⟩ := initial_spec x y b g₂
  obtain ⟨d,dx,dy,db⟩ := initial_spec (g x) (g y) (g b) (g g₂)
  have eq (j : ℕ) : g (initialY x y b g₂ j) = initialY (g x) (g y) (g b) (g g₂) j :=
    ((a.transport g).uniq d (by simp [ax,dx]) (by simp [ay,dy]) (by simp [ab,db]) j).2.1
  have h3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hp.out.one_le)
  exact entry75JinCoordinateCut p g 2 _ _ s i pt cut eq (fun j =>
    (d.bound h3 (by rw [dx]; exact hx) (by rw [dy]; exact hy) (by rw [db]; exact hb) hg j).2.1) hq
#print axioms entry75JinYCut
theorem entry75JinBCut (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (x y b g₂ s : K) (i : V) (pt : V → L) (cut : ℕ)
    (hx : ‖g x‖ ≤ (p:ℝ)^3) (hy : ‖g y‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖g b‖ ≤ (p:ℝ)^3) (hg : ‖g g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hq : ‖g s * pt i‖ ≤ ((p:ℝ)^6)⁻¹) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (((p:L)^3)^1 * jetShift (initialB (g x) (g y) (g b) (g g₂)) (g s * pt i) 0)
      (eval pt (MvPolynomial.map g (jetCut (jinCoordinateLayer p 1 (initialB x y b g₂) s i) cut))) := by
  obtain ⟨a,ax,ay,ab⟩ := initial_spec x y b g₂
  obtain ⟨d,dx,dy,db⟩ := initial_spec (g x) (g y) (g b) (g g₂)
  have eq (j : ℕ) : g (initialB x y b g₂ j) = initialB (g x) (g y) (g b) (g g₂) j :=
    ((a.transport g).uniq d (by simp [ax,dx]) (by simp [ay,dy]) (by simp [ab,db]) j).2.2
  have h3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hp.out.one_le)
  exact entry75JinCoordinateCut p g 1 _ _ s i pt cut eq (fun j =>
    (d.bound h3 (by rw [dx]; exact hx) (by rw [dy]; exact hy) (by rw [db]; exact hb) hg j).2.2) hq
#print axioms entry75JinBCut
end Q484.HeightGrid
