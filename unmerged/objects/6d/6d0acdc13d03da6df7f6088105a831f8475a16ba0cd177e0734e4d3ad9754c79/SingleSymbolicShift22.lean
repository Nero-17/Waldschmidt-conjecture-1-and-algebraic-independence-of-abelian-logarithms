import Q484.HeightFull.Rank61SingleSymbolic
import Q484.MixedFull.ProductJet

namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Height Q484.Local Q484.Smooth Q484.Arch MvPolynomial
open scoped Classical

set_option maxHeartbeats 2400000

theorem singleSymbolicShift22 {I J A F L : Type} [Field F] [Field L] [Fintype A]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d D N : ℕ} [NeZero N] (f : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (W : Col I J → A → MvPolynomial A F)
    (base : (Fin D → ZMod N) → A → F)
    (q : MvPolynomial A (MvPolynomial (MarkParam I J) F))
    (shift : Equiv.Perm (Fin d → ZMod N)) (order : ℕ)
    (node : MarkParam I J → F) (σ : F →+* L) (z : MarkParam I J → L) :
    let π := e.symm ∘ collapseCol ∘ f
    let label : (Fin d → ZMod N) ≃ Multiplicative (Fin d → ZMod N) :=
      ⟨fun y => Multiplicative.ofAdd (shift y), fun t => shift.symm t.toAdd,
        fun y => shift.symm_apply_apply y, fun t => by simp⟩
    let E := Equiv.prodCongr (Equiv.refl (JetIndex d order)) label
    let raw := fun t : Multiplicative (Fin d → ZMod N) =>
      rank61SingleSymbolic f e row col W (base (t.toAdd ∘ π)) q
    let paid := fun y : Fin d → ZMod N =>
      rank61SingleSymbolic f e row col W (base (shift y ∘ π)) q
    let left := productJet order raw
    left.submatrix E E = productJet order paid ∧
    (left.map (eval node)).submatrix E E = (productJet order paid).map (eval node) ∧
    ((left.map (MvPolynomial.map σ)).map (eval z)).submatrix E E =
      ((productJet order paid).map (MvPolynomial.map σ)).map (eval z) := by
  intro π label E raw paid left
  have eq : left.submatrix E E = productJet order paid := by
    change (productJet order raw).submatrix E E = productJet order (raw ∘ label)
    ext i j
    simp [productJet, shiftedJet, globalJetOrder, E]
  refine ⟨eq, ?_, ?_⟩
  · rw [← eq]
    rfl
  · rw [← eq]
    rfl

#print axioms singleSymbolicShift22
end Q484.HeightGrid
