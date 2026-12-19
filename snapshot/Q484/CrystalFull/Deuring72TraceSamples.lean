import Q484.CrystalFull.Deuring72TraceZeros

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine
universe u

theorem deuring72_torsion_kernel {K : Type u} {L : Type*}
    [Field K] [DecidableEq K] [IsAlgClosed K] [CharZero K]
    [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L] [Algebra K L]
    (count : TraceTorsionCount.{u} 0) (E : WeierstrassCurve K) [E.IsElliptic]
    [DecidableEq (E.toAffine.map (algebraMap K L)).FunctionField]
    (A : TraceAtlas (E.toAffine.map (algebraMap K L)))
    (good : E.toAffine.Point → Prop) (hg : ∀ᶠ z in cofinite, good z)
    (P : MvPolynomial Bool L) :
    aeval (traceFormulaCoords (E.toAffine.map (algebraMap K L))) P = 0 ↔
    ∀ t : {z : E.toAffine.Point // (∃ n : ℕ, 0 < n ∧ n • z = 0) ∧
        z ∈ affineOpen E.toAffine ∧ good z},
      eval (algebraMap K L ∘ affineCoords E.toAffine t.val) P = 0 := by
  let V := E.toAffine.map (algebraMap K L)
  let S := {z : E.toAffine.Point | (∃ n : ℕ, 0 < n ∧ n • z = 0) ∧
        z ∈ affineOpen E.toAffine ∧ good z}
  letI : Infinite S := (deuring72_infinite_samples count E good hg).to_subtype
  let r := Point.map (W' := E.toAffine) (Algebra.ofId K L)
  have ri : Function.Injective r := Point.map_injective (W' := E.toAffine) (Algebra.ofId K L)
  have aff (t : S) : r t.val ∈ affineOpen V :=
    fun h => t.property.2.1 (ri (h.trans (map_zero r).symm))
  have coord (z : E.toAffine.Point) (hz : z ≠ 0) :
      affineCoords V (r z) = algebraMap K L ∘ affineCoords E.toAffine z := by
    funext i
    cases z with
    | zero => exact (hz rfl).elim
    | some x y h => cases i <;> rfl
  rw [deuring72_zeros A (fun t : S => r t.val)
    (fun _ _ h => Subtype.ext (ri h)) aff P]
  apply forall_congr'
  intro t
  rw [coord t.val t.property.2.1]

end Q484.Crystal
