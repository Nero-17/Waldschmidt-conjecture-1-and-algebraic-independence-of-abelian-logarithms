import Q484.CrystalFull.JetHeightField

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth

set_option maxHeartbeats 800000 in
theorem jetField_generator_bounds {K I : Type*} [Field K] [NumberField K] [Fintype I]
    (D : Derivation K (MvPolynomial I K) (MvPolynomial I K)) :
    ∃ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ (∀ i, (D (X i)).totalDegree ≤ 1+k) ∧
      ∀ (φ : K →+* ℂ) i, simplexMass (MvPolynomial.map φ (D (X i))) ≤ B := by
  classical
  let mass := fun t : (K →+* ℂ) × I => simplexMass (MvPolynomial.map t.1 (D (X t.2)))
  have hm : ∀ t ∈ Finset.univ, 0 ≤ mass t := fun _ _ => simplexMass_nonneg _
  refine ⟨Finset.univ.sup (fun i => (D (X i)).totalDegree), ∑ t, mass t,
    Finset.sum_nonneg hm, ?_, ?_⟩
  · intro i
    exact (Finset.le_sup (f := fun j => (D (X j)).totalDegree)
      (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  · intro φ i
    change mass (φ,i) ≤ ∑ t, mass t
    exact Finset.single_le_sum hm (Finset.mem_univ (φ,i))

theorem centralTransport_numberField {ι K : Type*} [Field K] [NumberField K]
    [Fintype (HorizontalCoordinates ι)] (Δ : Polynomial K)
    (D : Derivation K (MvPolynomial (HorizontalCoordinates ι) K)
      (MvPolynomial (HorizontalCoordinates ι) K)) (u : K) :
    ∃ d r : ℕ, 0 < d ∧ 0 < r ∧
      ∀ P : MvPolynomial (HorizontalCoordinates ι) K, ∃ b : ℕ, 0 < b ∧
      ∀ H k : ℕ, (∀ i, (D (X i)).totalDegree ≤ 1+k) →
      let N := P.totalDegree + H*k
      let den := r^N * (H.factorial*d^H*b)
      let Q := centralTransport Δ D P u H
      0 < den ∧ Q.totalDegree ≤ N ∧
        C (den : K) * Q ∈ jetIntegral _ (integralClosure ℤ K).toSubring ∧
        ∀ (φ : K →+* ℂ) (B : ℝ), 0 ≤ B →
          (∀ i, simplexMass (MvPolynomial.map φ (D (X i))) ≤ B) →
          simplexMass (MvPolynomial.map φ Q) ≤
            (((H : ℝ)+1) * (max 1 (‖φ u‖ *
              ((Fintype.card (HorizontalCoordinates ι) : ℝ)*B*(N : ℝ))))^H *
              simplexMass (MvPolynomial.map φ P)) * max 1 ‖φ (Δ.eval 0)⁻¹‖ ^ N := by
  obtain ⟨d,r,hd,hr,hw,h⟩ := jetField_fixed D u Δ
  refine ⟨d,r,hd,hr,?_⟩
  intro P
  obtain ⟨b,hb,hp⟩ := jetField_poly P
  exact ⟨b,hb,fun H k hk =>
    centralTransport_joint (integralClosure ℤ K).toSubring Δ D u b d r hb hd hr hw h P hp H k hk⟩

end Q484.CrystalFull
