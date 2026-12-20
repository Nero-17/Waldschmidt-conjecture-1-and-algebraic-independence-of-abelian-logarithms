import Q484.CrystalFull.JetHeightNumberField
import Q484.CrystalFull.JetHeightStandard
import Q484.HeightComplex.GridNodeMass

namespace Q484.Signed.Direct
open Q484.CrystalFull Q484.HeightGrid Q484.Smooth MvPolynomial

theorem finalJetTransport_mass {ι F : Type} [Field F] [NumberField F]
    [Fintype (HorizontalCoordinates ι)] (Δ : Polynomial F)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    (u : F) (H k : ℕ) (hk : ∀ i, (D (X i)).totalDegree ≤ 1+k)
    (σ : F →ₐ[ℚ] ℂ) (B : ℝ) (hb : 0 ≤ B) (hd : ∀ i, nodeMass σ 1 (D (X i)) ≤ B)
    (f : MvPolynomial (ι × Fin 3) F) {M : ℝ} (hf : nodeMass σ 1 f ≤ M) :
    let N := (rename (Sum.inl : ι × Fin 3 → HorizontalCoordinates ι) f).totalDegree + H*k
    nodeMass σ 1 (centralTransport Δ D (rename Sum.inl f) u H) ≤
      (((H : ℝ)+1) * (max 1 (‖σ u‖ *
        ((Fintype.card (HorizontalCoordinates ι) : ℝ)*B*(N : ℝ))))^H *
        M) * max 1 ‖σ (Δ.eval 0)⁻¹‖ ^ N := by
  obtain ⟨_,_,_,_,h⟩ := centralTransport_numberField Δ D u
  obtain ⟨_,_,hp⟩ := h (rename Sum.inl f)
  simp only [gridNodeSimplex] at hd hf ⊢
  have hm := (hp H k hk).2.2.2 σ.toRingHom B hb hd
  rw [jetRename_mass] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf ?_) ?_)
  · positivity
  · positivity

#print axioms finalJetTransport_mass
end Q484.Signed.Direct
