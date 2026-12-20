import Q484.MixedFull.TrueVectorFiniteCost
import Q484.MixedFull.MixedGridWordEnvelope
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.ReceivingFull Q484.Division Q484.Smooth
open Q484.Spread Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem gridTupleMarked {dim n N : ℕ} [NeZero N] {T ρ K F : Type} [Fintype T] [DecidableEq T]
    [Field K] [Field F] [NumberField F] [Algebra K F] [Fintype ρ]
    {V : AbelianVariety K} {E : VectorExtension V} {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T)
    (C : RegularChart E.total base ρ)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (ok : FinitePlace F → Bool → FullGrid (Fin n) N → Prop)
    (B : FinitePlace F → ℝ) (H : ℝ)
    (hB : ∀ v, 0 ≤ B v) (hc : ∀ s, coefficientCost s B (fun _ => 0) ≤ H)
    (hN : ∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (B v))
    (hb : ∀ (v : FinitePlace F) s z, ok v s z →
      ∀ (keep : chartKeep C 0 pureLabel z) j t,
      v (sectionValue C.U (C.coord t) (gridBlock 0 pureLabel z j).toMul.left
        (keep j)) ≤ Real.exp (B v)) :
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ s, coefficientCost s f (fun _ => 0) ≤ H) ∧
      ∀ v y, y ∉ markedBad (ok v) → ∀ i, v (mixedGridTuple e C label y i) ≤ Real.exp (f v) := by
  refine ⟨B,hB,hc,?_⟩
  intro v y hy i
  let Y := fun (y : FullGrid (Fin n ⊕ T) N) (i : Option (Fin dim)) => (gridBlock 0 label y (i.map e)).1
  let x := (y.1.val : F) / N
  by_cases keep : mixedKeep C (Y y)
  · rw [mixedGridTuple, dif_pos keep]
    exact ht i
  · rw [mixedGridTuple, dif_neg keep, Pi.zero_apply, map_zero]
    exact (Real.exp_pos _).le

#print axioms gridTupleMarked
end Q484.QuantTheta
