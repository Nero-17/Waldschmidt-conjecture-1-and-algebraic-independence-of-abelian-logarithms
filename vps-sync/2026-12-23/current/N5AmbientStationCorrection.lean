import JV10ShiftWord1720

namespace Q484.Tensor
open scoped Classical

/-- The correction is applied after inclusion, so only the main letters
need to preserve the box. The empty sum leaves precisely the correction. -/
theorem n5AmbientStationCorrection {K E Register Shift : Type*}
    [Field K] [AddCommGroup E] [Module K E]
    (box : Submodule K E) (coupling : Bool → Module.End K E)
    (shift : Register → Shift → Module.End K E)
    (hc : ∀ b, ∀ x ∈ box, coupling b x ∈ box)
    (hs : ∀ r a, ∀ x ∈ box, shift r a x ∈ box)
    (R s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (Register × Shift)))
    (weight : ∀ i, Fin (count i) → K) (D : Fin s → Module.End K E) :
    let main := fun i j => weight i j • boxWord1712 box
      (fun b => restrictBox1720 box (coupling b) (hc b))
      (fun r a => restrictBox1720 box (shift r a) (hs r a)) (word i j)
    let ambient := fun i j => weight i j •
      ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod
    ∃ term : ∀ i, Option (Fin (count i)) → (box →ₗ[K] E),
      (∀ i, term i none = (D i).comp box.subtype) ∧
      (∀ i j, term i (some j) = box.subtype.comp (main i j)) ∧
      (∀ i j, term i (some j) = (ambient i j).comp box.subtype) ∧
      (∀ i, (∑ j, term i j) = (D i).comp box.subtype +
        ∑ j, (ambient i j).comp box.subtype) ∧
      (∀ i (x : box), (∑ j, term i j) x = D i (box.subtype x) +
        ∑ j, weight i j •
          ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod (box.subtype x)) ∧
      (∀ i, count i = 0 → (∑ j, term i j) = (D i).comp box.subtype) ∧
      (∀ i, Fintype.card (Option (Fin (count i))) ≤ 3 * R + 1) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * R + 1)^s := by
  intro main ambient
  obtain ⟨_, _, _, card, total⟩ := boxWordStation1712 box
    (fun b => restrictBox1720 box (coupling b) (hc b))
    (fun r a => restrictBox1720 box (shift r a) (hs r a))
    R s count hn word weight (fun _ => 0)
  let term := fun (i : Fin s) (o : Option (Fin (count i))) =>
    o.elim ((D i).comp box.subtype) (fun j => box.subtype.comp (main i j))
  have lift (i : Fin s) (j : Fin (count i)) :
      term i (some j) = (ambient i j).comp box.subtype := by
    change box.subtype.comp (main i j) = _
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, main, ambient, LinearMap.smul_apply, map_smul,
      embedWord1720 box coupling shift hc hs]
  have station (i : Fin s) : (∑ j, term i j) = (D i).comp box.subtype +
      ∑ j, (ambient i j).comp box.subtype := by
    rw [Fintype.sum_option]
    exact congrArg (fun t => (D i).comp box.subtype + t)
      (Finset.sum_congr rfl (fun j _ => lift i j))
  refine ⟨term, fun _ => rfl, fun _ _ => rfl, lift, station, ?_, ?_, card, total⟩
  · intro i x
    rw [station, LinearMap.add_apply, LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, ambient, LinearMap.smul_apply]
  · intro i hi
    rw [station, Finset.sum_eq_zero, add_zero]
    intro j _
    exact False.elim (Nat.not_lt_zero j.val (j.isLt.trans_le hi.le))

#print axioms n5AmbientStationCorrection
end Q484.Tensor
