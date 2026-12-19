import Q484.SignedFull.SingleAddShift23
import Q484.HeightFull.OrbitGridUnit

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height

theorem singleShiftUnit23 {I : Type} [LinearOrder I] {d n N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I (PairIndex I)) (single : Fin n ≃ SingleCol I (PairIndex I))
    (r : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N)
    (f : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
    (hf : ∀ a b, f (a+b) = f a + f b)
    (shift : Equiv.Perm (Fin n → ZMod N))
    (hs : ∀ y, Multiplicative.ofAdd (shift y ∘ single.symm ∘ collapseCol ∘ idx) =
      rankArchShift idx r c (fun _ a _ => f a)
        (Multiplicative.ofAdd (y ∘ single.symm ∘ collapseCol ∘ idx))) :
    ∃ D : (Matrix (Fin n) (Fin n) (ZMod N))ˣ, ∀ y, shift y = D.val.mulVec y := by
  let T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N) :=
    { toEquiv := shift, map_add' := singleAddShift23 idx single r c f hf shift hs }
  let A : (Fin n → ZMod N) ≃ₗ[ZMod N] (Fin n → ZMod N) :=
    { toAddEquiv := T, map_smul' := (T.toAddMonoidHom.toZModLinearMap N).map_smul }
  exact ⟨orbitGridUnit (Equiv.refl _) A, fun y => (orbitGridUnit_mulVec (Equiv.refl _) A y).symm⟩

#print axioms singleShiftUnit23
end Q484.HeightGrid
