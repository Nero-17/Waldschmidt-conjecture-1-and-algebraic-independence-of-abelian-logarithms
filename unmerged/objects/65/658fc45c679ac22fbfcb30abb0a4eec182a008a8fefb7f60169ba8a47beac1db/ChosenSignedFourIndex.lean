import Q484.HeightFull.OrbitFourDrop

namespace Q484.HeightGrid
open Q484.CompareFull Q484.NodeVary Q484.Stopping Q484.MovingCompare Q484.Tensor Q484.Upper
open scoped Classical
theorem chosen_signed_four_index {k d N D w m : ℕ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    (hi : ∀ (γ : CoordinateAut (Fin k → Fin d) N)
      (U : Submodule ℚ ((Fin k → Fin d) → ℚ)), Module.finrank ℚ U < w →
      D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
        (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index)
    (U : Submodule ℚ ((Fin k → Fin d) → ℚ)) (hu : Module.finrank ℚ U < w)
    {b : ℝ} {y : (Fin k → Fin d) → ℂ}
    (hne : U ≠ ⊥) {height : ℕ} (hb : (2:ℝ)^height ≤ b)
    (basis : ∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice U),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      U = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ)))
    (hclose : Metric.infDist (WithLp.toLp 2 y)
      (complexSpace U : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ (2:ℝ)^(-((m:ℝ)^4))) :
    ∀ g₀ : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
      Four (relabelGroup g₀ S) (D:ℝ) b m y := by
  obtain ⟨r,v,hv,hspan⟩ := basis
  have hr : 0 < r := by
    by_contra! hz
    have he : r = 0 := Nat.eq_zero_of_le_zero hz
    subst r
    apply hne
    simpa using hspan
  have hnorm (i : Fin r) : ‖(v i).val‖ ≤ b := by
    apply le_trans _ hb
    apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 2^height)).mpr
    intro a
    rw [Int.norm_eq_abs]
    exact_mod_cast hv i a
  exact Q484.Height.orbitFourDrop hi U hu hr v hnorm hclose

#print axioms chosen_signed_four_index
end Q484.HeightGrid
