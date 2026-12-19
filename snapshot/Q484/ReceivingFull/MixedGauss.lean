import Q484.ReceivingFull.MixedCoord

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth

variable {n dim l : ℕ} {T : Type}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    {K F L : Type} [Field K] [Field F] [Algebra K F] [NormedField L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (x : F) (X : Option (Fin dim) → E.ambientPoints F) (σ : F →+* L) {δ H : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hH : 1 ≤ H) (hx : ‖σ x‖ ≤ 1)
    (hb : ∀ (keep : mixedKeep C X) (j : Option (Fin dim)) (t : ρ) (m : Fin n → ℕ),
      ‖σ (sectionJet C D (X j) (keep j) (C.coord t) m)‖ * δ ^ (∑ a, m a) ≤ H)

include hδ hδ' hH hx hb

theorem mixedCoordinates_gauss :
    ∀ u k, ‖σ (mixedCoordinates e h C D x X u k)‖ * δ ^ (∑ a, k a) ≤ H := by
  intro u k
  have h0 : 0 ≤ H := zero_le_one.trans hH
  by_cases keep : mixedKeep C X
  · rw [mixedCoordinates, dif_pos keep]
    cases u with
    | inl t =>
      simp only [Sum.elim_inl, affineJet]
      refine (mul_le_one₀ ?_ (pow_nonneg hδ _) (pow_le_one₀ hδ hδ')).trans hH
      split
      · exact hx
      · split <;> simp
    | inr j =>
      simp only [Sum.elim_inr]
      by_cases hk : k ∈ Set.range (inflateIndex (mixedBlock e h j.1))
      · obtain ⟨m,rfl⟩ := hk
        rw [inflateIndex_sum, inflateJet,
          (inflateIndex_injective (mixedBlock e h j.1)).extend_apply]
        exact hb keep j.1 j.2 m
      · rw [inflateJet, Function.extend_apply' _ _ _ hk]
        simpa using h0
  · rw [mixedCoordinates, dif_neg keep]
    simpa using h0

theorem mixedLetterGauss (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) {M : ℝ}
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M) (k : Fin l → ℕ) :
    ‖σ (letterCoeff q (mixedCoordinates e h C D x X) k)‖ * δ^(∑ i, k i) ≤
      M * H^q.totalDegree :=
  discLetterGauss σ ultra q _ hδ hH
    (mixedCoordinates_gauss e h C D x X σ hδ hδ' hH hx hb) hq k

#print axioms mixedCoordinates_gauss
#print axioms mixedLetterGauss
end Q484.ReceivingFull
