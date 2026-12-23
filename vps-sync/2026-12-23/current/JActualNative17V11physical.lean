import JActualNative17V11rootlabel
import JActualNative17V11labelomit
namespace Q484.Native1421
open scoped Classical
theorem physicalRelabel17 {K I A : Type} [Field K] [Fintype I] [AddCommGroup A]
    (r N : ℕ) [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (ξ : I → K) (hξ : ∀ i, ξ i ^ N = 1)
    (d : Fin (r+2) → Fin 2 → ZMod N)
    (ι : (Fin (r+2) → Fin 2 → ZMod N) →+ A) (q : A) :
    ∃ δ : (Fin (r+2) → Fin 2 → ZMod N) × (I → ZMod N),
      δ.1 = d ∧ (∀ i, rootLabel ζ (δ.2 i) = ξ i) ∧
      (∀ (a : ℤ) (T : Fin (r+2) → Fin 2 → ZMod N) (W : I → ZMod N),
        a • (q - ι d) + ι (divisionRelabel δ ((a : ZMod N), (T,W))).2.1 = a • q + ι T ∧
        (∀ i, rootLabel ζ ((divisionRelabel δ ((a : ZMod N), (T,W))).2.2 i) =
          rootLabel ζ (W i) * ξ i ^ a)) ∧
      (Finset.univ.filter (fun x : ZMod N × ((Fin (r+2) → Fin 2 → ZMod N) × (I → ZMod N)) =>
        ∃ i, (divisionRelabel δ x).2.1 i = 0)).card * N^2 ≤
        (r+2) * Fintype.card (ZMod N × ((Fin (r+2) → Fin 2 → ZMod N) × (I → ZMod N))) := by
  obtain ⟨w, hw, hshift⟩ := rootLabel_coordinate_relabel hζ ξ hξ
  refine ⟨(d,w), rfl, hw, ?_, hpActualLabelOmission r N (d,w)⟩
  intro a T W
  constructor
  · exact divisionRelabel_ambient_point ι d q a T
  · exact hshift a W
#print axioms physicalRelabel17
end Q484.Native1421
