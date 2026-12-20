import Q484.MixedFull.MixedGoodGrid
import Q484.ReceivingFull.MixedCoord

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.Mixed
open Q484.Spread Q484.TangentBase Q484.ReceivingFull Q484.Arch
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem keepOfReceivingRows {K F L : Type} [Field K] [Field F] [NontriviallyNormedField L]
    [Algebra K F] [Algebra K L] {A : AbelianVariety K} {E : VectorExtension A}
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {dim n N : ℕ} [NeZero N] {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F) (σ : F →ₐ[K] L)
    (chart : Finset (FullGrid (Fin n ⊕ T) N)) {H : ℝ}
    (rows : ∀ y ∉ chart, ∀ a : Option (Fin n ⊕ T),
      rowBound E C.U C.coord H (receivingVector E T σ (gridBlock 0 label y a)).1) :
    ∀ y ∉ chart, mixedKeep C (fun j : Option (Fin dim) => (gridBlock 0 label y (j.map e)).1) := by
  intro y hy j
  obtain ⟨h, _⟩ := rows y hy (j.map e)
  change (gridBlock 0 label y (j.map e)).1.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U
  rw [show (⊥ : PrimeSpectrum F) = (receivingArrow σ).left (⊥ : PrimeSpectrum L) from
    Subsingleton.elim (α := PrimeSpectrum F) _ _]
  exact h

#print axioms keepOfReceivingRows
end Q484.QuantTheta
