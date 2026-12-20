import Q484.ChartPhysical.PaperOriginal

namespace Q484.ChartPhysical

/-- The projection and exceptional set are fixed before either index is chosen. -/
theorem threeFourRank23 {G Y β F W Emb : Type} [Fintype G] [Fintype Y]
    [DecidableEq Y] [Field F] {S : Finset β} (idx : Y ≃ G × ↥S)
    (τ : Emb → F →+* ℂ) (raw : W → Matrix Y Y F) (U : Matrix Y Y F)
    (shift : W → Emb → Matrix Y Y ℂ)
    {bad : Finset G} {cc M m : ℕ} {R T : ℝ}
    (hR : 1 ≤ R) (hbad : bad.card * ⌊R⌋₊^40 ≤ 2 * Fintype.card G)
    (hU : ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (cc:ℝ)))
    (hbits : (Fintype.card Y : ℝ) * (1/2:ℝ)^(M/4) ≤ (2:ℝ)^(-(m:ℝ)*R^T))
    (hphys : ∀ w σ, ∃ D E : Matrix Y Y ℂ, (raw w).map (τ σ) = shift w σ + D + E ∧
      D.rank ≤ bad.card * S.card ∧ ∀ i j, ‖E i j‖ ≤ (1/2:ℝ)^(M/4)) :
    ∀ w σ,
           let A := (raw w * U).map (τ σ)
           let op := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Y)
           ∃ D E : Matrix Y Y ℂ, A = shift w σ + D + E ∧
             D.rank * ⌊R⌋₊^31 ≤ (2*cc+2) * Fintype.card Y ∧
             ‖op E‖ ≤ (2:ℝ)^(-(m:ℝ)*R^T) ∧
             ‖op D‖ ≤ ‖op A‖ + ‖op (shift w σ)‖ + (2:ℝ)^(-(m:ℝ)*R^T) := by
  intro w σ
  exact paperOriginal idx (τ σ) (raw w) U (shift w σ) (M := M) (m := m)
    (R := R) (T := T) hR hbad hU hbits (hphys w σ)

#print axioms threeFourRank23
end Q484.ChartPhysical
