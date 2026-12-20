import Q484.CrystalFull.JointPhaseAffine
import Q484.CrystalFull.JointPhaseLetter
import Q484.Readout.SeriesAffine
import Q484.Readout.SeriesInflate

namespace Q484.CrystalFull
open Q484.FourierCut Q484.JointCrystal Q484.Crystal Q484.Height Q484.Readout Q484.Local
open Matrix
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

def jointPureIndex (s : Bool) (b : Fin 2) : Fin 2 ↪ Fin d where
  toFun a := h.symm (if s then .moving a b else .fixed a b)
  inj' := by
    intro i j he
    cases s <;> simpa using he

def jointColumnJets {F σ T : Type} [Field F] (y : Fin d → ZMod N)
    (marked : T → (Fin d → ℕ) → F)
    (pure : Bool → Fin 2 → σ → (Fin 2 → ℕ) → F) :
    Unit ⊕ (T ⊕ (Bool × Fin 2 × σ)) → (Fin d → ℕ) → F :=
  Sum.elim (fun _ => affineJet (((jointLabelBlocks h N y).1.val : F) / N) (h.symm .scalar))
    (Sum.elim marked (fun p => inflateJet (jointPureIndex h p.1 p.2.1)
      (pure p.1 p.2.1 p.2.2)))

theorem joint_column_series {F σ T : Type} [Field F] (τ : F →+* ℂ)
    (hU : U.det = 2 * Real.pi * Complex.I)
    (y : Fin d → ZMod N) (r : ℝ) (w : Fin d → ℂ)
    (marked : T → (Fin d → ℕ) → F)
    (pure : Bool → Fin 2 → σ → (Fin 2 → ℕ) → F)
    (z : Unit ⊕ (T ⊕ (Bool × Fin 2 × σ)) → ℂ)
    (h0 : z (.inl ()) =
      ((fun i => (Q484.FourierCut.gridPoint (torsionEquiv d N y) i : ℂ)) +
        ∑ j, ((r : ℂ) * w j) • symbolDirections (curveBoxBasis h U B m c) j)
        (h.symm .scalar))
    (hm : ∀ u, HasSum (fun k => τ (marked u k) * ∏ j, ((r : ℂ) * w j) ^ k j)
      (z (.inr (.inl u))))
    (hp : ∀ s b u, HasSum (fun k => τ (pure s b u k) *
      ∏ j, ((r : ℂ) * w (jointPureIndex h s b j)) ^ k j) (z (.inr (.inr (s,b,u))))) :
    ∀ u, HasSum (fun k => τ (jointColumnJets h y marked pure u k) *
      ∏ j, ((r : ℂ) * w j) ^ k j) (z u) := by
  rintro (⟨⟩ | u | ⟨s,b,u⟩)
  · rw [h0]
    exact joint_scalar_series h U B m c τ hU y r w
  · exact hm u
  · exact inflateJet_hasSum τ (jointPureIndex h s b) (pure s b u)
      (fun j => (r : ℂ) * w j) (hp s b u)

theorem joint_pure_direction (w : Fin d → ℂ) (s : Bool) (b a : Fin 2) :
    (∑ j, w j • symbolDirections (curveBoxBasis h U B m c) j) (jointPureIndex h s b a) =
      ((if s then U * B else U) *ᵥ (fun i => w (jointPureIndex h s b i))) a /
        (2 * Real.pi * Complex.I) := by
  let P := Q484.JointCrystal.periodMatrix U * Q484.JointCrystal.jetMatrix B m c
  let k : Col I (PairIndex I) := if s then .moving a b else .fixed a b
  have he : (∑ j, P k (h j) * w j) =
      ((if s then U * B else U) *ᵥ (fun i => w (jointPureIndex h s b i))) a := by
    have ht : (P *ᵥ (w ∘ h.symm)) k =
        ((if s then U * B else U) *ᵥ (fun i => w (jointPureIndex h s b i))) a := by
      unfold P Q484.JointCrystal.periodMatrix Q484.JointCrystal.jetMatrix
      rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
      cases s
      · rfl
      · simp only [if_true, ← mulVec_mulVec]
        rfl
    rw [← ht]
    simp only [Matrix.mulVec, dotProduct]
    simpa using Equiv.sum_comp h (fun j => P k j * w (h.symm j))
  change (∑ j, w j • symbolDirections (curveBoxBasis h U B m c) j) (h.symm k) = _
  rw [← he,Finset.sum_apply,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [Pi.smul_apply, smul_eq_mul, symbolDirections,curveBoxBasis,
    transpose_apply,submatrix_apply,Equiv.apply_symm_apply,P]
  ring

end
end Q484.CrystalFull
