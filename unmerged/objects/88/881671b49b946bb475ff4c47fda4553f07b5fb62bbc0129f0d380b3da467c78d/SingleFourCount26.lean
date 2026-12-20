import Q484.HeightFull.ChosenCutBasis
import Q484.HeightFull.OrbitFourDrop
namespace Q484.HeightGrid
open Q484.CompareFull Q484.NodeVary Q484.Stopping Q484.MovingCompare Q484.Tensor Q484.Upper
open Q484.Height Q484.Scales Q484.Main Q484.Readout Q484.QuantTheta
open scoped Classical
theorem singleFourCount26 {κ : Type} [Fintype κ]
    {k d N D w m b l j : ℕ}
    (idx : (Fin k → Fin d) ≃ κ)
    {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    (hi : ∀ (γ : CoordinateAut (Fin k → Fin d) N)
      (U : Submodule ℚ ((Fin k → Fin d) → ℚ)), Module.finrank ℚ U < w →
      D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
        (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index)
    (V : Submodule ℚ (κ → ℚ)) (hu : Module.finrank ℚ (pull idx V) < w)
    {y : (Fin k → Fin d) → ℂ}
    (hne : V ≠ ⊥)
    (basis : ∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice V),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^Scales.count b l j) ∧
      V = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ)))
    (hclose : Metric.infDist (WithLp.toLp 2 y)
      (complexSpace (pull idx V) : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ (2:ℝ)^(-((m:ℝ)^4))) :
    ∀ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
      Four (relabelGroup g S) (D:ℝ) ((2:ℝ)^Scales.count b l j) m y := by
  obtain ⟨r,v,hv,hspan⟩ := basis
  have hr : 0 < r := by
    by_contra! hz
    have he : r = 0 := Nat.eq_zero_of_le_zero hz
    subst r
    apply hne
    simpa using hspan
  intro g
  refine orbitFourDrop hi (pull idx V) hu hr (v.map (latticeEquiv idx V)) ?_ hclose g
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  change ‖(v i).val (idx a)‖ ≤ _
  rw [Int.norm_eq_abs]
  exact_mod_cast hv i (idx a)
#print axioms singleFourCount26
end Q484.HeightGrid
