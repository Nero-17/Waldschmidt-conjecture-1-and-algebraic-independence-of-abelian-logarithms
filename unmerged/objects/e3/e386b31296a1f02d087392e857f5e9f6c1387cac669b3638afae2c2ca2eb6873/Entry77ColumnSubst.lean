import Q484.Katz.Entry77ColumnNodeShears
import Q484.Katz.Entry77Subst
import Q484.Katz.Entry77ShearBounds
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.CrystalFull Q484.Criterion Q484.Smooth MvPolynomial
noncomputable section
set_option maxHeartbeats 1800000
variable {L : Type} [Field L] [CharZero L]
theorem entry77ColumnSubst_eval (σ : L →+* ℂ) (z : Entry77V → ℂ)
    (q : MvPolynomial Entry77V ℚ) :
    eval z (MvPolynomial.map σ (entry77Subst entry77ShearIdx (MvPolynomial.map (algebraMap ℚ L) q))) =
      aeval (entry77Pt (fiveShears (z ∘ entry77ShearIdx))) q := by
  rw [entry77Subst_eval]
  let t := entry77Pt (fiveShears (z ∘ entry77ShearIdx))
  have eq : ((eval t).comp (MvPolynomial.map σ)).comp (MvPolynomial.map (algebraMap ℚ L)) =
      (aeval t : MvPolynomial Entry77V ℚ →ₐ[ℚ] ℂ).toRingHom := by
    ext i
    · simp
    · simp
  exact DFunLike.congr_fun eq q

theorem entry77ColumnSubst [Fintype (Col Empty Empty)] [DecidableEq (Col Empty Empty)]
    {d : ℕ} (h : Fin d ≃ Letter Unit) (U : Frame ℂ) (σ : L →+* ℂ) (z : Entry77V → ℂ)
    (p : MvPolynomial (MarkIndex Empty Empty ⊕ (Fin 2 × Fin 2)) ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℚ) (k : ℕ) :
    let Z := fiveShears (z ∘ entry77ShearIdx)
    let A₀ := A.map (algebraMap ℚ ℂ)
    let f := aeval (markedEntries 0 Z) p
    let g := aeval (markedEntries 0 A₀) p
    let e := entry77ColumnFull h
    let w := fun i : Fin k → Fin (d+1) => MvPolynomial.map (algebraMap ℚ L)
      (entry77FullPoly entry77Idx p A (e ∘ i))
    globalFullTransform (fun _ : Fin k => entry77ColumnNode h U Z)
      (fun i => eval z (MvPolynomial.map σ (entry77Subst entry77ShearIdx (w i)))) =
      Q484.Readout.pureCoordinates k (rawFrame U Z 0 ∘ e) -
        (f / g) • Q484.Readout.pureCoordinates k (rawFrame U A₀ 0 ∘ e) := by
  intro Z A₀ f g e w
  simp only [w,entry77ColumnSubst_eval]
  exact (entry77ColumnNodeShears h U (z ∘ entry77ShearIdx) entry77Idx
    (entry77Pt Z) (fun _ _ => rfl) p A k).2
#print axioms entry77ColumnSubst
end
end Q484.Katz
