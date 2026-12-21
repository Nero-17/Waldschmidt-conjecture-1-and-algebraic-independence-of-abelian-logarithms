import JV10ShiftWord1720
namespace Q484.Tensor
open scoped Classical
noncomputable section
variable {I K Register Shift : Type} [Fintype I] [Field K]

def supportBoxAB (S : Finset I) : Submodule K (I → K) where
  carrier := {x | ∀ i ∉ S, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    exact (congrArg₂ (· + ·) (hx i hi) (hy i hi)).trans (zero_add _)
  smul_mem' := by
    intro c x hx i hi
    change c * x i = 0
    rw [hx i hi,mul_zero]

theorem crossBlockZeroAB (S : Finset I) (M : Matrix I I K)
    (h : ∀ i ∉ S, ∀ j ∈ S, M i j = 0) :
    ∀ x ∈ supportBoxAB (K := K) S, M.mulVecLin x ∈ supportBoxAB S := by
  intro x hx i hi
  change ∑ j, M i j * x j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ S
  · rw [h i hi j hj,zero_mul]
  · rw [hx j hj,mul_zero]

theorem stationOutsideCorrectionAB (S : Finset I)
    (C : Bool → Matrix I I K) (T : Register → Shift → Matrix I I K)
    (hc : ∀ b, ∀ i ∉ S, ∀ j ∈ S, C b i j = 0)
    (ht : ∀ r a, ∀ i ∉ S, ∀ j ∈ S, T r a i j = 0)
    (R s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (Register × Shift)))
    (weight : ∀ i, Fin (count i) → K) (correction : Fin s → Module.End K (I → K)) :
    let box := supportBoxAB (K := K) S
    ∃ term : ∀ i, Option (Fin (count i)) → Module.End K box,
      (∀ i (x : box), correction i x.val + box.subtype ((∑ j, term i j) x) =
        correction i x.val + ∑ j, weight i j •
          ((word i j).map (Sum.elim (fun b => (C b).mulVecLin)
            (fun u => (T u.1 u.2).mulVecLin))).prod (box.subtype x)) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * R + 1)^s := by
  intro box
  obtain ⟨term,he,hcount⟩ := embedStation1720 box (fun b => (C b).mulVecLin)
    (fun r a => (T r a).mulVecLin) (fun b => crossBlockZeroAB S (C b) (hc b))
    (fun r a => crossBlockZeroAB S (T r a) (ht r a)) R s count hn word weight (fun _ => 0)
  refine ⟨term,?_,hcount⟩
  intro i x
  exact congrArg (fun y => correction i x.val + y)
    (by simpa only [LinearMap.zero_apply,map_zero,zero_add] using he i x)
end
end Q484.Tensor
