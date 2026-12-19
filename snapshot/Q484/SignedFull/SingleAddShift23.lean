import Q484.SignedFull.AxisSinglePerm

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height

theorem singleAddShift23 {I : Type} [LinearOrder I] {d n N : ℕ}
    (idx : Fin d ≃ Col I (PairIndex I)) (single : Fin n ≃ SingleCol I (PairIndex I))
    (r : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N)
    (f : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
    (hf : ∀ a b, f (a+b) = f a + f b)
    (shift : Equiv.Perm (Fin n → ZMod N))
    (hs : ∀ y, Multiplicative.ofAdd (shift y ∘ single.symm ∘ collapseCol ∘ idx) =
      rankArchShift idx r c (fun _ a _ => f a)
        (Multiplicative.ofAdd (y ∘ single.symm ∘ collapseCol ∘ idx))) :
    ∀ x y, shift (x+y) = shift x + shift y := by
  let φ : (Fin n → ZMod N) →ₗ[ZMod N] MOneCoords I (ZMod N) × PureCopies (ZMod N) :=
    (columnSplit I N).toLinearMap.comp
      ({ toFun := fun x => x ∘ single.symm ∘ collapseCol,
         map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } :
        (Fin n → ZMod N) →ₗ[ZMod N] (Col I (PairIndex I) → ZMod N))
  have hi : Function.Injective φ := by
    intro x y h
    have eq : x ∘ single.symm ∘ collapseCol = y ∘ single.symm ∘ collapseCol :=
      (columnSplit I N).injective h
    funext i
    simpa only [Function.comp_apply,collapse_select,Equiv.symm_apply_apply] using
      congrFun eq (selectCol (single i))
  let T := rankArchShiftLabels r c (fun _ a _ => f a)
  have ht (x) : φ (shift x) = T (φ x) := by
    have eq := congrArg (rankArchLabels (N:=N) idx) (hs x)
    rw [rankArchShift, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at eq
    simpa [rankArchLabels, Function.comp_def, φ, T] using eq
  intro x y
  apply hi
  rw [ht, map_add φ x y, map_add φ (shift x) (shift y), ht, ht]
  generalize φ x = u
  generalize φ y = v
  rcases u with ⟨⟨s,a,b⟩,D⟩
  rcases v with ⟨⟨t,e,g⟩,E⟩
  simp [T, rankArchShiftLabels, hf, add_smul, add_assoc, add_left_comm, add_comm]

#print axioms singleAddShift23
end Q484.HeightGrid
