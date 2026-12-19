import Q484.CrystalFull.JetHeightLogClear

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth

theorem jetHeight_enlarge {I F : Type*} [Field F] (A : Subring F)
    (P : MvPolynomial I F) (r b n N : ℕ) (hn : n ≤ N)
    (h : C ((↑(r^n*b : ℕ)) : F) * P ∈ jetIntegral I A) :
    C ((↑(r^N*b : ℕ)) : F) * P ∈ jetIntegral I A := by
  have he : r^N*b = r^(N-n)*(r^n*b) := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hn]
  rw [he,Nat.cast_mul,map_mul,mul_assoc]
  exact (jetIntegral I A).mul_mem (jetIntegral_C A (jet_nat_mem A _)) h

set_option maxHeartbeats 800000 in
theorem jetStandardTransport_family (ι : Type*) [Fintype ι] {F : Type*} [Field F] [NumberField F]
    (A B : Polynomial F) (u : F) :
    ∃ d r k : ℕ, ∃ R : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ R ∧
      ∀ (D H b : ℕ), 0 < b →
      let N := D + H*k
      let den := r^N * (H.factorial*d^H*b)
      let cost := (H:ℝ) * Real.log ((H:ℝ)+2) + R * ((D:ℝ)+H)
      0 < den ∧ Real.log den ≤ Real.log b + cost ∧
      ∀ f : MvPolynomial (ι × Fin 3) F, f.totalDegree ≤ D →
        C (b : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
        let Q := jetStandardTransport A B f u H
        Q.totalDegree ≤ N ∧ C (den : F) * Q ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
        ∀ φ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map φ Q))) ≤
          Real.log (max 1 (simplexMass (MvPolynomial.map φ f))) + cost := by
  obtain ⟨d,r,k,L,hd,hr,hL,h⟩ := jetStandardTransport_log ι A B u
  let R := max L ((Real.log r + Real.log d)*((k:ℝ)+1))
  have hR : 0 ≤ R := hL.trans (le_max_left _ _)
  refine ⟨d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb
  refine ⟨by positivity,?_,?_⟩
  · have hrd := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr)
    have hdd := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
    rw [← add_assoc]
    exact (jetHeight_log_den d r b _ H hd hr hb).trans (add_le_add le_rfl
      ((jetHeight_linear D H k (add_nonneg hrd hdd) le_rfl).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
  · intro f hf hi
    obtain ⟨_,hdeg,hint,_,hm⟩ := h f b hb hi H
    have hN := Nat.add_le_add_right hf (H*k)
    refine ⟨hdeg.trans hN,jetHeight_enlarge _ _ r _ _ _ hN hint,?_⟩
    intro φ
    exact (hm φ).trans (add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul (le_max_left _ _) (add_le_add (Nat.cast_le.mpr hf) le_rfl)
        (by positivity) hR)))

end Q484.CrystalFull
