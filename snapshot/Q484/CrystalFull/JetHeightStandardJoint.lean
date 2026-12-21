import Q484.CrystalFull.JetHeightStandard

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth

theorem jetStandardTransport_joint (ι : Type*) [Fintype ι] {F : Type*} [Field F] [NumberField F]
    (A B : Polynomial F) (u : F) :
    ∃ d r k : ℕ, ∃ L : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧
      ∀ (f : MvPolynomial (ι × Fin 3) F) (b : ℕ), 0 < b →
      C (b : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
      ∀ H : ℕ,
      let N := f.totalDegree + H*k
      let den := r^N * (H.factorial*d^H*b)
      let Q := jetStandardTransport A B f u H
      0 < den ∧ Q.totalDegree ≤ N ∧
        C (den : F) * Q ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
        ∀ φ : F →+* ℂ, simplexMass (MvPolynomial.map φ Q) ≤
          (((H : ℝ)+1) * (max 1 (‖φ u‖ *
            ((Fintype.card (HorizontalCoordinates ι) : ℝ)*L*(N : ℝ))))^H *
            simplexMass (MvPolynomial.map φ f)) *
            max 1 ‖φ ((A^3-27*B^2).eval 0)⁻¹‖ ^ N := by
  obtain ⟨d,r,hd,hr,hw,h⟩ := jetField_fixed (jetStandardField ι A B) u (A^3-27*B^2)
  obtain ⟨k,L,hL,hk,hD⟩ := jetField_generator_bounds (jetStandardField ι A B)
  refine ⟨d,r,k,L,hd,hr,hL,?_⟩
  intro f b hb hf H
  have e := centralTransport_joint (integralClosure ℤ F).toSubring (A^3-27*B^2)
    (jetStandardField ι A B) u b d r hb hd hr hw h (rename Sum.inl f)
    (jetRename_integral _ _ _ hf) H k hk
  dsimp only at e
  rw [jetRename_degree] at e
  refine ⟨e.1,e.2.1,e.2.2.1,?_⟩
  intro φ
  have t := e.2.2.2 φ L hL (hD φ)
  rw [jetRename_mass] at t
  exact t

end Q484.CrystalFull
