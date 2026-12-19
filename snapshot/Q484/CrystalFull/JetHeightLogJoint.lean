import Q484.CrystalFull.JetHeightLog

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth

theorem jetHeight_linear (D H k : ℕ) {a R : ℝ} (hr : 0 ≤ R) (ha : a ≤ R) :
    a * (((D+H*k : ℕ) : ℝ)+H) ≤ R * ((k:ℝ)+1) * ((D:ℝ)+H) := by
  refine (mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ ((D+H*k : ℕ) : ℝ)+H)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (Nat.cast_nonneg (α := ℝ) k)]

set_option maxHeartbeats 900000 in
theorem jetStandardTransport_log (ι : Type*) [Fintype ι] {F : Type*} [Field F] [NumberField F]
    (A B : Polynomial F) (u : F) :
    ∃ d r k : ℕ, ∃ R : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ R ∧
      ∀ (f : MvPolynomial (ι × Fin 3) F) (b : ℕ), 0 < b →
      C (b : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
      ∀ H : ℕ,
      let N := f.totalDegree + H*k
      let den := r^N * (H.factorial*d^H*b)
      let Q := jetStandardTransport A B f u H
      let cost := (H:ℝ) * Real.log ((H:ℝ)+2) + R * ((f.totalDegree:ℝ)+H)
      0 < den ∧ Q.totalDegree ≤ N ∧
        C (den : F) * Q ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
        Real.log den ≤ Real.log b + cost ∧
        ∀ φ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map φ Q))) ≤
          Real.log (max 1 (simplexMass (MvPolynomial.map φ f))) + cost := by
  obtain ⟨d,r,k,L,hd,hr,hL,h⟩ := jetStandardTransport_joint ι A B u
  let c := fun φ : F →+* ℂ => ‖φ u‖ * ((Fintype.card (HorizontalCoordinates ι) : ℝ)*L)
  let w := fun φ : F →+* ℂ => max 1 ‖φ ((A^3-27*B^2).eval 0)⁻¹‖
  obtain ⟨T,hT⟩ := (Set.finite_range (fun φ => 1+c φ+Real.log (w φ))).bddAbove
  let R := max 0 (max T (Real.log r + Real.log d))
  have hR : 0 ≤ R := le_max_left _ _
  refine ⟨d,r,k,R*((k:ℝ)+1),hd,hr,by positivity,?_⟩
  intro f b hb hf H
  obtain ⟨hp,hdeg,hi,hm⟩ := h f b hb hf H
  refine ⟨hp,hdeg,hi,?_,?_⟩
  · rw [← add_assoc]
    exact (jetHeight_log_den d r b _ H hd hr hb).trans
      (add_le_add le_rfl (jetHeight_linear f.totalDegree H k hR
        ((le_max_right _ _).trans (le_max_right _ _))))
  · intro φ
    have hc : 0 ≤ c φ := by unfold c; positivity
    have hw : 1 ≤ w φ := le_max_left _ _
    have he := hm φ
    rw [← mul_assoc ‖φ u‖] at he
    have ht : 1+c φ+Real.log (w φ) ≤ R :=
      (hT (Set.mem_range_self φ)).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [← add_assoc]
    exact (jetHeight_log_arch H (f.totalDegree+H*k) hc hw he).trans
      (add_le_add le_rfl (jetHeight_linear f.totalDegree H k hR ht))

end Q484.CrystalFull
