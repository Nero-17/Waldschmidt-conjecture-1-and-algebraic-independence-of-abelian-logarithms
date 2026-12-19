import Q484.MixedSlots.ThreeShiftLedgerPreserveN7

namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Mixed
open scoped Classical

theorem threeShiftLedgerInvariantN7 {G A : Type} [Group G] {N d : ℕ} [NeZero N]
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : G →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (good : A → Prop) (regular : (Fin d → Fin N) → Prop)
    (preserve : ∀ γ y, good y ↔
      regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd)) :
    ∀ γ y, good (threeGridAction t (U γ) y) ↔ good y := by
  intro γ y
  have h := preserve 1 (threeGridAction t (U γ) y)
  have one (z : A) : threeGridAction t (U 1) z = z := by
    rw [map_one]
    change t (Multiplicative.ofAdd ((1 : Matrix (Fin d) (Fin d) (ZMod N)).mulVec
      (t.symm z).toAdd)) = z
    rw [Matrix.one_mulVec]
    exact t.apply_symm_apply z
  rw [one] at h
  exact h.trans (preserve γ y).symm

theorem threeShiftLedgerFilledActionN7 {F K A I : Type} [Field F] [Field K]
    [Algebra F K] [Algebra F ℂ] {N d : ℕ} [NeZero N]
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (K ≃ₐ[F] K) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (good : A → Prop) (regular : (Fin d → Fin N) → Prop)
    (preserve : ∀ γ y, good y ↔
      regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd))
    (embed : K →ₐ[F] ℂ) (values : A → I → K) (coords : (Fin d → Fin N) → I → ℂ)
    (h : ∀ (γ : K ≃ₐ[F] K) y, good y → ∀ i, embed (γ (values y i)) =
      coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i) :
    let filled := fun y => if good y then values y else 0
    ∀ (γ : K ≃ₐ[F] K) y i, γ (filled y i) = filled (threeGridAction t (U γ) y) i := by
  intro filled γ y i
  have inv := threeShiftLedgerInvariantN7 t U good regular preserve γ y
  by_cases hy : good y
  · simp only [filled, if_pos hy, if_pos (inv.mpr hy)]
    apply embed.injective
    have hz := h 1 (threeGridAction t (U γ) y) (inv.mpr hy) i
    have one (z : A) : threeGridAction t (U 1) z = z := by
      rw [map_one]
      change t (Multiplicative.ofAdd ((1 : Matrix (Fin d) (Fin d) (ZMod N)).mulVec
        (t.symm z).toAdd)) = z
      rw [Matrix.one_mulVec]
      exact t.apply_symm_apply z
    rw [one] at hz
    exact (h γ y hy i).trans hz.symm
  · simp only [filled, if_neg hy, if_neg (mt inv.mp hy), Pi.zero_apply, map_zero]

#print axioms threeShiftLedgerInvariantN7
#print axioms threeShiftLedgerFilledActionN7
end Q484.MixedSlots
