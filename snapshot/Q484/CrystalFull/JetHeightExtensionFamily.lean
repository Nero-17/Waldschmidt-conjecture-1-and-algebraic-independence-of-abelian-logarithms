import Q484.CrystalFull.JetHeightExtension

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth

set_option maxHeartbeats 1100000 in
theorem jetStandardTransport_extension_family (ι : Type*) [Fintype ι]
    {F : Type*} [Field F] [NumberField F] (A B : Polynomial F) (u : F) :
    ∃ d r k : ℕ, ∃ R : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ R ∧
      ∀ (D H b : ℕ), 0 < b →
      let N := D + H*k
      let den := r^N * (H.factorial*d^H*b)
      let cost := (H:ℝ) * Real.log ((H:ℝ)+2) + R * ((D:ℝ)+H)
      0 < den ∧ Real.log den ≤ Real.log b + cost ∧
      ∀ (K : Type*) [Field K] [CharZero K] (j : F →+* K)
        (f : MvPolynomial (ι × Fin 3) K), f.totalDegree ≤ D →
        C (b : K) * f ∈ jetIntegral _ (integralClosure ℤ K).toSubring →
        let Q := jetStandardTransport (A.map j) (B.map j) f (j u) H
        Q.totalDegree ≤ N ∧ C (den : K) * Q ∈ jetIntegral _ (integralClosure ℤ K).toSubring ∧
        ∀ φ : K →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map φ Q))) ≤
          Real.log (max 1 (simplexMass (MvPolynomial.map φ f))) + cost := by
  obtain ⟨d,r,k,L,hd,hr,hL,h⟩ := jetStandardTransport_extension ι A B u
  let c := fun φ : F →+* ℂ => ‖φ u‖ * ((Fintype.card (HorizontalCoordinates ι) : ℝ)*L)
  let w := fun φ : F →+* ℂ => max 1 ‖φ ((A^3-27*B^2).eval 0)⁻¹‖
  obtain ⟨T,hT⟩ := (Set.finite_range (fun φ => 1+c φ+Real.log (w φ))).bddAbove
  let R := max 0 (max T (Real.log r + Real.log d))
  have hR : 0 ≤ R := le_max_left _ _
  refine ⟨d,r,k,R*((k:ℝ)+1),hd,hr,by positivity,?_⟩
  intro D H b hb
  refine ⟨by positivity,?_,?_⟩
  · rw [← add_assoc]
    exact (jetHeight_log_den d r b _ H hd hr hb).trans
      (add_le_add le_rfl (jetHeight_linear D H k hR
        ((le_max_right _ _).trans (le_max_right _ _))))
  · intro K _ _ j f hf hi
    obtain ⟨_,hdeg,hint,hm⟩ := h K j f b hb hi H
    have hN := Nat.add_le_add_right hf (H*k)
    refine ⟨hdeg.trans hN,jetHeight_enlarge _ _ r _ _ _ hN hint,?_⟩
    intro φ
    have hc : 0 ≤ c (φ.comp j) := by unfold c; positivity
    have hw : 1 ≤ w (φ.comp j) := le_max_left _ _
    have he := hm φ
    rw [← mul_assoc ‖(φ.comp j) u‖] at he
    have ht : 1+c (φ.comp j)+Real.log (w (φ.comp j)) ≤ R :=
      (hT (Set.mem_range_self (φ.comp j))).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [← add_assoc]
    exact (jetHeight_log_arch H (f.totalDegree+H*k) hc hw he).trans
      (add_le_add le_rfl ((jetHeight_linear f.totalDegree H k hR ht).trans
        (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hf) le_rfl) (by positivity))))

end Q484.CrystalFull
