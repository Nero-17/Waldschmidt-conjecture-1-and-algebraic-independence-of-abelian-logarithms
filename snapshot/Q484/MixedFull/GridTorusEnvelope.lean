import Q484.Mixed.RowCost
import Q484.MixedFull.RootRowEnvelope
import Q484.QuantFull.TorusReceive

open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry Q484.General Q484.Readout Q484.QuantTheta Q484.Local

variable {K F T : Type} [Field K] [Field F] [Algebra K F]
  {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
  (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
  (Q : vectorPoints E T F) (R : E.points × Additive (T → Kˣ))

theorem gridTorus_pow (hQ : N • Q = vectorMarked E T R)
    (x : FullGrid (Fin n ⊕ T) N) (i : T) :
    (gridTorus label Q x i : F)^N = ((vectorMarked (L := F) E T R).2.toMul i : F)^x.1.val := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
  exact congrArg (fun z : Fˣ => (z : F)) (vector_row_power E T R Q label hQ x.1.val x.2.1 i)

theorem gridTorusEnvelope [NumberField F] (hQ : N • Q = vectorMarked E T R)
    {H : ℝ} (hx : jointEnvelope (K := F) (fun z => ∃ i,
      ((vectorMarked (L := F) E T R).2.toMul i : F) = z ∨ ((vectorMarked (L := F) E T R).2.toMul i : F)⁻¹ = z) H) :
    jointEnvelope (K := F) (fun z => ∃ x i,
      (gridTorus label Q x i : F) = z ∨ (gridTorus label Q x i : F)⁻¹ = z) H :=
  rootRowEnvelope (vectorMarked (L := F) E T R).2.toMul
    (fun x : FullGrid (Fin n ⊕ T) N => x.1.val) (gridTorus label Q)
    (NeZero.pos N) (fun x => x.1.isLt.le) (gridTorus_pow label Q R hQ) hx

#print axioms gridTorusEnvelope
end Q484.Mixed
