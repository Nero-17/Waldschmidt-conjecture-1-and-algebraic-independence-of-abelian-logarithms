import Q484.MixedFull.OriginalNodePlaces
import Q484.Local.DiscParameterDegree
import Q484.MixedFull.MarkGridPerm
import Q484.MixedFull.MarkGrid
import Q484.Readout.NodeFieldUniform
import Q484.OneEquation.IntegerSites
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.Mixed
open Q484.ChartPhysical Q484.CompareFull Q484.TraceNext Q484.MovingCompare
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

open Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000
open Q484.Stopping Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Corners Q484.Compression Q484.General
open scoped Matrix Fin.CommRing
variable {n k : ℕ} {σ : Type} [Fintype σ] {seq deg : ℕ → ℕ}
local notation "l" => Fintype.card (Fin 1 × Letter (Fin n))


variable [NumberField K]
open NumberField IsDedekindDomain Q484.Criterion Q484.ReceivingFull
omit [NumberField K] [Algebra K ℂ] in
theorem originalRawDegree
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    {N J m : ℕ} [NeZero N] {F : Type} [Field F] [Algebra K F]
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    {A₁ A₂ : Type}
    (q : BoundedAlphabet (A₁ × A₂) l m → MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
    (cut : ℕ) :
    let Gr := FullGrid (Fin n) N
    let idx := globalJetOrder Gr l J
    let a := fun u => discLetter (flattenShift n) C label ((flattenShift n).symm (.inl ()))
      (Readout.shiftBlock (flattenShift n)) Δ (q u) cut J
    let original := boundedExtension m (fun _ : Unit => fun u =>
      shiftedJet (jetIndices l J) idx 1 (fun x j => zeroSpecialize (a u x j))) ()
    ∀ (w : (A₁ × A₂) × BoundedFrequency l m) i j,
      (original (trueIndex (nodeDigit w)) i j).totalDegree ≤ 2*(cut + J)+cut := by
  intro Gr idx a original w i j
  have h := discWordTrue m (fun u => shiftedJet (jetIndices l J) idx 1
    (fun x j => zeroSpecialize (a u x j))) (nodeDigit w)
  unfold original
  rw [h]
  simp only [shiftedJet, Matrix.of_apply]
  split
  · apply (zeroSpecialize_degree _).trans
    unfold a discLetter
    split
    · exact discParameterDegree (flattenShift n) _ cut J _ _
    · simp
  · simp

#print axioms originalRawDegree
end Q484.Mixed

