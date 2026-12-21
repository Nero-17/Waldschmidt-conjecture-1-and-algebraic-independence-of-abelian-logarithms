import JV10RowsB1712

namespace Q484.Tensor
open scoped Classical
noncomputable section
variable {K E Register Shift : Type*} [Field K] [AddCommGroup E] [Module K E]
    (box : Submodule K E) (coupling : Bool → Module.End K E)
    (shift : Register → Shift → Module.End K E)
    (hc : ∀ b, ∀ x ∈ box, coupling b x ∈ box)
    (hs : ∀ r a, ∀ x ∈ box, shift r a x ∈ box)

def restrictBox1720 (f : Module.End K E) (h : ∀ x ∈ box, f x ∈ box) : Module.End K box :=
  (f.comp box.subtype).codRestrict box (fun x => h x.val x.property)

include hc hs in
theorem embedWord1720 (word : List (Bool ⊕ (Register × Shift))) (x : box) :
    box.subtype (boxWord1712 box
      (fun b => restrictBox1720 box (coupling b) (hc b))
      (fun r a => restrictBox1720 box (shift r a) (hs r a)) word x) =
    (word.map (Sum.elim coupling (fun u => shift u.1 u.2))).prod (box.subtype x) := by
  induction word with
  | nil => simp [boxWord1712]
  | cons letter word ih =>
    cases letter with
    | inl b =>
      simp only [boxWord1712,List.map_cons,List.prod_cons,Sum.elim_inl,Module.End.mul_apply]
      exact congrArg (coupling b) ih
    | inr t =>
      simp only [boxWord1712,List.map_cons,List.prod_cons,Sum.elim_inr,Module.End.mul_apply]
      exact congrArg (shift t.1 t.2) ih

include hc hs in
theorem embedStation1720 (R s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (Register × Shift)))
    (weight : ∀ i, Fin (count i) → K) (correction : Fin s → Module.End K box) :
    ∃ term : ∀ i, Option (Fin (count i)) → Module.End K box,
      (∀ i (x : box), box.subtype ((∑ j, term i j) x) =
        box.subtype (correction i x) + ∑ j, weight i j •
          ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod (box.subtype x)) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * R + 1)^s := by
  obtain ⟨term,hterm,_,_,hcount⟩ := boxWordStation1712 box
    (fun b => restrictBox1720 box (coupling b) (hc b))
    (fun r a => restrictBox1720 box (shift r a) (hs r a)) R s count hn word weight correction
  refine ⟨term,?_,hcount⟩
  intro i x
  rw [hterm, LinearMap.add_apply, map_add, LinearMap.sum_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [LinearMap.smul_apply, map_smul, embedWord1720 box coupling shift hc hs]
end
end Q484.Tensor
