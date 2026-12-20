import Q484.HeightDisk.LongGroupEquiv
namespace Q484.HeightDisk
open PowerSeries
open scoped Classical
set_option maxHeartbeats 1200000
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem markedOrbitLocalDeepOne (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    {H : AddSubgroup E.toAffine.Point} (e : parameterDisk p K ≃+ H)
    (he : ∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val)
    (m : ℕ) (P : E.toAffine.Point) (h : m • P ∈ H) :
    ∃ q : K, ‖q‖ ≤ ((p:ℝ)^10)⁻¹ ∧ longGroupPoint E W T q = (p^4*m) • P := by
  let z := e.symm ⟨m • P,h⟩
  refine ⟨((p^4 : ℕ) • z).val, ?_, ?_⟩
  · change ‖(p^4 : ℕ) • z.val‖ ≤ _
    rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow,
      ← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap', Padic.norm_p]
    have hz : ‖z.val‖ ≤ ((p:ℝ)^6)⁻¹ := z.property
    exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (p:ℝ)⁻¹ ^ 4)).trans
      (by rw [inv_pow, ← mul_inv, ← pow_add]; exact le_rfl)
  · rw [← he, map_nsmul, mul_smul]
    unfold z
    rw [e.apply_symm_apply]
    rfl

#print axioms markedOrbitLocalDeepOne
theorem markedOrbitLocalDeep (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    {H : AddSubgroup E.toAffine.Point} (e : parameterDisk p K ≃+ H)
    (he : ∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val)
    (m : ℕ) (hP : ∀ P : E.toAffine.Point, m • P ∈ H) :
    ∃ q : E.toAffine.Point → K, ∀ M : ℕ, (p^4*m) ∣ M → ∀ P : E.toAffine.Point,
      ‖q (M • P)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ M • P = longGroupPoint E W T (q (M • P)) := by
  classical
  have ha : ∀ R : E.toAffine.Point, ∃ q : K, (∃ P : E.toAffine.Point, R = (p^4*m) • P) →
      ‖q‖ ≤ ((p:ℝ)^10)⁻¹ ∧ R = longGroupPoint E W T q := by
    intro R
    by_cases hr : ∃ P : E.toAffine.Point, R = (p^4*m) • P
    · obtain ⟨P,rfl⟩ := hr
      obtain ⟨q,hq,hg⟩ := markedOrbitLocalDeepOne p E W T e he m P (hP P)
      exact ⟨q,fun _ => ⟨hq,hg.symm⟩⟩
    · exact ⟨0,fun h => (hr h).elim⟩
  choose q hq using ha
  refine ⟨q,?_⟩
  rintro M ⟨k,rfl⟩ P
  exact hq _ ⟨k • P,mul_smul _ _ _⟩

#print axioms markedOrbitLocalDeep
end Q484.HeightDisk


