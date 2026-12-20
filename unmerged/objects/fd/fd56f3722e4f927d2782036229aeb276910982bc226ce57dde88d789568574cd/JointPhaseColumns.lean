import Q484.CrystalFull.JointPhaseAffine
import Q484.CrystalFull.JointPhaseLetter
import Q484.Readout.SeriesAffine
import Q484.Readout.SeriesInflate

namespace Q484.CrystalFull
open Q484.FourierCut Q484.JointCrystal Q484.Crystal Q484.Height Q484.Readout Q484.Local
open scoped Classical
set_option maxHeartbeats 2800000
noncomputable section

def jointColumns (I J F : Type) : (Col I J → F) ≃
    F × (I → Fin 2 → F) × (J → F) × (Fin 2 → Fin 2 → F) × (Fin 2 → Fin 2 → F) where
  toFun y := (y .scalar, fun i a => y (.log i a), fun j => y (.center j),
    fun b a => y (.moving a b), fun b a => y (.fixed a b))
  invFun x := fun
    | .scalar => x.1
    | .log i a => x.2.1 i a
    | .center j => x.2.2.1 j
    | .moving a b => x.2.2.2.1 b a
    | .fixed a b => x.2.2.2.2 b a
  left_inv y := by funext s; cases s <;> rfl
  right_inv x := rfl

def jointLabelBlocks {I J : Type} {d : ℕ} (h : Fin d ≃ Col I J) (N : ℕ) :
    (Fin d → ZMod N) ≃ ZMod N × (I → Fin 2 → ZMod N) × (J → ZMod N) ×
      (Fin 2 → Fin 2 → ZMod N) × (Fin 2 → Fin 2 → ZMod N) :=
  (Equiv.arrowCongr h (Equiv.refl _)).trans (jointColumns I J (ZMod N))

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d N : ℕ} [NeZero N]
    (h : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)

theorem joint_scalar_grid (hU : U.det = 2 * Real.pi * Complex.I)
    (y : Fin d → ZMod N) (r : ℝ) (w : Fin d → ℂ) :
    ((fun i => (Q484.FourierCut.gridPoint (torsionEquiv d N y) i : ℂ)) +
      ∑ j, ((r : ℂ) * w j) • symbolDirections (curveBoxBasis h U B m c) j)
      (h.symm .scalar) =
      ((jointLabelBlocks h N y).1.val : ℂ) / N + (r : ℂ) * w (h.symm .scalar) := by
  rw [joint_scalar_chart h U B m c hU]
  simp only [Q484.FourierCut.gridPoint, Complex.ofReal_div, Complex.ofReal_natCast]
  rfl

theorem joint_scalar_series {F : Type} [Field F] (τ : F →+* ℂ)
    (hU : U.det = 2 * Real.pi * Complex.I)
    (y : Fin d → ZMod N) (r : ℝ) (w : Fin d → ℂ) :
    HasSum (fun k => τ (affineJet (((jointLabelBlocks h N y).1.val : F) / N)
      (h.symm .scalar) k) * ∏ j, ((r : ℂ) * w j) ^ k j)
      (((fun i => (Q484.FourierCut.gridPoint (torsionEquiv d N y) i : ℂ)) +
        ∑ j, ((r : ℂ) * w j) • symbolDirections (curveBoxBasis h U B m c) j)
        (h.symm .scalar)) := by
  rw [joint_scalar_grid h U B m c hU]
  simpa only [map_div₀,map_natCast] using
    affineJet_hasSum (((jointLabelBlocks h N y).1.val : F) / N) (h.symm .scalar) τ
      (fun j => (r : ℂ) * w j)

end
end Q484.CrystalFull
