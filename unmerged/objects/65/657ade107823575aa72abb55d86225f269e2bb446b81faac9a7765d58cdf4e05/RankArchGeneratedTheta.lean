import Q484.HeightFull.MarkedOrbitZeta
import Q484.HeightFull.MarkedOrbitSigma
import Q484.HeightFull.MarkedOrbitLocalInput
namespace Q484.HeightFull
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Height Q484.Signed
set_option maxHeartbeats 2000000

theorem rankArchGeneratedTheta (p : ℕ) [hp : Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (short : PowerSeries ℚ_[p]) (hX : longX W⁻¹ T E.b₂ = 1 + X^2 * short)
    {I A : Type} [LinearOrder I] [AddCommGroup A]
    (P : I → A) (q t : A → ℚ_[p]) (j : PairIndex I)
    (small : ∀ i, ‖q (P i)‖ ≤ ((p:ℝ)^6)⁻¹)
    (ht : ‖orbitTq P q t j‖ ≤ twistRadius p) :
    let z := q (P j.val.1)
    let w := q (P j.val.2)
    let Z := sigmaSeries (longX W⁻¹ T E.b₂)
    orbitΘ P q (bernardiSum short) j = ((z+w)*hValue Z (z+w))/(z*hValue Z z*(w*hValue Z w)) ∧
      (∀ y, y = z ∨ y = w ∨ y = z+w → Summable (fun n : ℕ => Z.coeff n * y^n)) ∧
      ‖-(t (P j.val.1)*w)‖ ≤ twistRadius p := by
  intro z w Z
  refine ⟨?_,?_,by rw [norm_neg]; exact ht⟩
  · unfold orbitΘ
    simp only [markedOrbitSigma hX] <;> rfl
  intro y hy
  have h : ‖y‖ ≤ ((p:ℝ)^6)⁻¹ := by
    rcases hy with rfl|rfl|rfl
    · exact small _
    · exact small _
    · exact (IsUltrametricDist.norm_add_le_max z w).trans (max_le (small _) (small _))
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans hp1
  obtain ⟨ha0,hA,ht₀,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  have hbnd := (longUnits p W⁻¹ T E.a₁ E.b₂ ha0 hA ht₀ ha1 ht1 hb).2.2.2.2.2.1
  refine Summable.of_norm (hValue_summable (A := 1) (B := (p:ℝ)^3) (P := Z)
    (fun n => by rw [one_mul]; exact hbnd.2 n) (by positivity) ?_)
  calc
    _ ≤ (p:ℝ)^3 * ((p:ℝ)^6)⁻¹ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((p:ℝ)^3)⁻¹ := by field_simp
    _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))
#print axioms rankArchGeneratedTheta
end Q484.HeightFull
