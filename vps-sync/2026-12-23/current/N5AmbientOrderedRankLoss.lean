import N5AmbientStationCorrection

namespace Q484.Tensor
open scoped Classical
open Module
set_option maxHeartbeats 1800000

theorem n5AmbientOrderedRankLoss {K E Register Shift : Type*}
    [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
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
    let j := box.subtype
    let A := fun i => D i + ∑ k, ambient i k
    let B := fun i => ∑ k, main i k
    let loss := fun i => finrank K (LinearMap.range ((D i).comp j))
    let Δ := fun w : List (Fin s) =>
      (w.map A).prod.comp j - j.comp (w.map B).prod
    (∀ i, (A i).comp j - j.comp (B i) = (D i).comp j) ∧
    Δ [] = 0 ∧
    (∀ w, finrank K (LinearMap.range (Δ w)) ≤ (w.map loss).sum) ∧
    (∀ {F : Type*} [AddCommGroup F] [Module K F] (read : E →ₗ[K] F) (w : List (Fin s)),
      finrank K (LinearMap.range (read.comp (Δ w))) ≤ (w.map loss).sum) ∧
    (∀ order : Fin s ≃ Fin s,
      finrank K (LinearMap.range (Δ (List.ofFn order))) ≤ ∑ i, loss i) := by
  intro main ambient j A B loss Δ
  obtain ⟨term,_,inner,outer,_⟩ :=
    n5AmbientStationCorrection box coupling shift hc hs R s count hn word weight D
  have station (i : Fin s) : (A i).comp j - j.comp (B i) = (D i).comp j := by
    have lift (k : Fin (count i)) : (ambient i k).comp j = j.comp (main i k) :=
      (outer i k).symm.trans (inner i k)
    apply LinearMap.ext
    intro x
    have same (k : Fin (count i)) : ambient i k (j x) = j (main i k x) :=
      DFunLike.congr_fun (lift k) x
    simp only [A,B,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,
      LinearMap.sum_apply,map_sum,same,add_sub_cancel_right]
  have empty : Δ [] = 0 := by
    apply LinearMap.ext
    intro x
    simp [Δ]
  have step (i : Fin s) (w : List (Fin s)) :
      Δ (i :: w) = ((D i).comp j).comp (w.map B).prod + (A i).comp (Δ w) := by
    rw [← station i]
    apply LinearMap.ext
    intro x
    simp only [Δ,List.map_cons,List.prod_cons,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.comp_apply,Module.End.mul_apply,map_sub]
    abel
  have bound (w : List (Fin s)) : finrank K (LinearMap.range (Δ w)) ≤ (w.map loss).sum := by
    induction w with
    | nil => simp [empty]
    | cons i w ih =>
      rw [step,List.map_cons,List.sum_cons]
      refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_))
      · exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      · rw [LinearMap.range_comp]
        exact (Submodule.finrank_map_le _ _).trans ih
  refine ⟨station,empty,bound,?_,?_⟩
  · intro F _ _ read w
    rw [LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans (bound w)
  · intro order
    have h := bound (List.ofFn order)
    rw [List.map_ofFn,List.sum_ofFn] at h
    exact h.trans_eq (Equiv.sum_comp order loss)

#print axioms n5AmbientOrderedRankLoss
end Q484.Tensor
