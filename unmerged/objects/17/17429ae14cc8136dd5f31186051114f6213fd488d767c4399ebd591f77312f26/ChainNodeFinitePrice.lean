import Q484.SingleCrystal.ChainNodeRealFromPrices

namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Upper Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
open scoped Classical
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
local notation "WindowLabels" => (upperMarks (I:=I))

theorem chainNodeFinitePrice {K : Type} [Field K] (L : Type) [NormedField L] [Algebra K L]
    (g₂ g₃ : Bool → K) (u t : ∀ i, WindowLabels i → K) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ (p:ℝ)^12 ≤ Real.exp C ∧
    (∀ i j, ‖algebraMap K L (curveCoefficient (K:=fun _ : Unit => Empty)
      (fun _ => g₂ i) (fun _ => g₃ i) (fun _ j => j.elim) (fun _ j => j.elim) j)‖ ≤ Real.exp C) ∧
    (∀ i j, ‖algebraMap K L (curveCoefficient (K:=fun _ : Unit => WindowLabels i)
      (fun _ => g₂ true) (fun _ => g₃ true) (fun _ => u i) (fun _ => t i) j)‖ ≤ Real.exp C) := by
  let f := fun a : Bool × CurveIndex (fun _ : Unit => Empty) =>
    ‖algebraMap K L (curveCoefficient (K:=fun _ : Unit => Empty)
      (fun _ => g₂ a.1) (fun _ => g₃ a.1) (fun _ j => j.elim) (fun _ j => j.elim) a.2)‖
  let g := fun a : Σ i, CurveIndex (fun _ : Unit => WindowLabels i) =>
    ‖algebraMap K L (curveCoefficient (K:=fun _ : Unit => WindowLabels a.1)
      (fun _ => g₂ true) (fun _ => g₃ true) (fun _ => u a.1) (fun _ => t a.1) a.2)‖
  obtain ⟨A,hA⟩ := (Set.finite_range f).bddAbove
  obtain ⟨B,hB⟩ := (Set.finite_range g).bddAbove
  let C := max ((p:ℝ)^12) (max A B)
  have h : C ≤ Real.exp C := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp C)
  refine ⟨C, le_trans (by positivity : 0 ≤ (p:ℝ)^12) (le_max_left _ _),
    (le_max_left _ _).trans h, ?_, ?_⟩
  · intro i j
    exact (hA (Set.mem_range_self (f:=f) (i,j))).trans
      ((le_max_left A B).trans ((le_max_right _ _).trans h))
  · intro i j
    exact (hB (Set.mem_range_self (f:=g) ⟨i,j⟩)).trans
      ((le_max_right A B).trans ((le_max_right _ _).trans h))

#print axioms chainNodeFinitePrice
end Q484.JointCrystal
