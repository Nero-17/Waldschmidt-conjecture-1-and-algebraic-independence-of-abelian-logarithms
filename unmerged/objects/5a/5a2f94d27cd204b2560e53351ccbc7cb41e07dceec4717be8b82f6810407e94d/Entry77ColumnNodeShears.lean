import Q484.Katz.Entry77ColumnNodePoly
import Q484.Crystal.Unipotent
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.CrystalFull Q484.Criterion Q484.Smooth MvPolynomial
noncomputable section
set_option maxHeartbeats 1800000
theorem entry77ColumnNodeShears [Fintype (Col Empty Empty)] [DecidableEq (Col Empty Empty)]
    {d : ℕ} (h : Fin d ≃ Letter Unit) (U : Frame ℂ) (z : Fin 5 → ℂ)
    {V : Type} (idx : Fin 2 × Fin 2 → V) (pt : V → ℂ)
    (hz : ∀ i j, pt (idx (i,j)) = fiveShears z i j)
    (p : MvPolynomial (MarkIndex Empty Empty ⊕ (Fin 2 × Fin 2)) ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℚ) (k : ℕ) :
    let Z := fiveShears z
    let A₀ := A.map (algebraMap ℚ ℂ)
    let f := aeval (markedEntries 0 Z) p
    let g := aeval (markedEntries 0 A₀) p
    let e := entry77ColumnFull h
    (fun w : Fin k → Col Empty Empty => aeval pt (entry77FullPoly idx p A w)) =
      polyH k (Q484.Readout.pureCoordinates k) (jetMatrix Z 0 0)
        (jetMatrix A₀ 0 0) (jetDirection Empty Empty ℂ) f g ∧
    globalFullTransform (fun _ : Fin k => entry77ColumnNode h U Z)
      (fun w => aeval pt (entry77FullPoly idx p A (e ∘ w))) =
      Q484.Readout.pureCoordinates k (rawFrame U Z 0 ∘ e) -
        (f / g) • Q484.Readout.pureCoordinates k (rawFrame U A₀ 0 ∘ e) := by
  intro Z A₀ f g e
  refine ⟨entry77FullPoly_eval idx pt Z hz (fiveShears_det z) p A k,?_⟩
  simpa only [Z,f,g,e,A₀,fiveShears_det,one_pow,mul_one] using
    entry77ColumnNodePoly h U (fiveShears z) idx pt hz p A k
#print axioms entry77ColumnNodeShears
end
end Q484.Katz
