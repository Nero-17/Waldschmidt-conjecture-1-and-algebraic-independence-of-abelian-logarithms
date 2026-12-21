import Q484.MixedFull.Selected
import Q484.HeightGrid.OrbitUnramified
import Q484.Division.Normalization
namespace Q484.Mixed
open Q484.Division NumberField
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] 
  [NumberField K]  [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]

open Q484.Upper Module
open scoped Classical TensorProduct
open MvPolynomial Matrix Q484.Criterion

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
def ArithmeticCut (R : E.points × Additive (T → Kˣ))
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ex : V →+ fieldRows E.total ℂ) (basis : Module.Basis I ℤ ex.ker)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (f : MvPolynomial (I ⊕ T) ℚ) (p : ℕ) {C : Type} [Field C] (fp : C) : Prop :=
    let τ := (2 : ℂ) * Real.pi * Complex.I
    let power := max 2 f.totalDegree
    let m := Fintype.card (I ⊕ T) * power
    let d := Fintype.card (Fin m → Letter (I ⊕ T))
    let B := 100 * d * m
    ∃ (frame : (I → ℂ) ≃ₗ[ℂ] V) (y : V) (w : T → ℂ)
      (anchor : I ⊕ T → ℤ) (coeff : (Fin m → Letter (I ⊕ T)) → ℚ) (j q : ℕ → ℕ),
    let expE := ex.comp frame.toLinearMap.toAddMonoidHom
    let u := Sum.elim (frame.symm y) (complexTorusFrame.symm w)
    let U := τ • period (T := T) (periodMatrix frame t)⁻¹ τ⁻¹
    let v := Sum.elim (t y) w
    let δ := 1 / (B : ℝ)
    2 ≤ m ∧ 0 < B ∧ τ ≠ 0 ∧
    (∀ z : I → ℂ, expE z = 0 ↔ ∀ i, ∃ n : ℤ, z i = n) ∧
    (∀ i, frame (Pi.single i 1) = (basis i : V)) ∧
    complexProductExp expE u =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R) ∧
    IsUnit U.det ∧
    periodComparison (period (periodMatrix frame t) τ) v (τ, -(U *ᵥ v), U) =
      (τ, 0, τ • (1 : Matrix (I ⊕ T) (I ⊕ T) ℂ)) ∧
    aeval (fun i => (anchor i : ℂ)) f ≠ 0 ∧
    (∀ x, continuousRationalFunctional ℂ coeff (sample m τ U x) = U.det ^ power * aeval x f) ∧
    Tendsto (fun r => stageSize d (level B d r) (j r)) atTop atTop ∧
    Tendsto (fun r => degree B r (j r)) atTop atTop ∧
    (∀ᶠ r in atTop, SelectedAt m τ U v p B d r (j r) (q r)) ∧
    MarkedMixedCut (L := L) E T I R expE u m p B d τ U v j q δ f anchor fp coeff

theorem cut_of_selection (R : E.points × Additive (T → Kˣ))
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ex : V →+ fieldRows E.total ℂ) (basis : Module.Basis I ℤ ex.ker)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (f : MvPolynomial (I ⊕ T) ℚ) (p : ℕ) {C : Type} [Field C] (fp : C) (hz : fp = 0)
    (h : SelectedComparison (L := L) E T I R ex basis t f p) :
    ArithmeticCut (L := L) E T I R ex basis t f p fp :=
  selected_mixed_cut (L := L) E T I R ex basis t f p fp hz h

#print axioms cut_of_selection
end Q484.Mixed
