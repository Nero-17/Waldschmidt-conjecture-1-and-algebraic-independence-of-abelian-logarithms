import N5LiftBlockZero
import N5AmbientStationCorrection

namespace Q484.Tensor
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {R Shift Label I X Λ : Type}

def n5CommonBox (X Λ : Type) (box : R → I → Label) (chosen : R → Label) :
    Submodule ℂ (N5Product X Λ R I → ℂ) where
  carrier := {x | ∀ k i, box k (i.2.2 k) ≠ chosen k → x i = 0}
  zero_mem' := by intro k i h; rfl
  add_mem' := by
    intro x y hx hy k i h
    change x i + y i = 0
    rw [hx k i h,hy k i h,add_zero]
  smul_mem' := by
    intro c x hx k i h
    change c * x i = 0
    rw [hx k i h,mul_zero]

def n5BoxMask (box : R → I → Label) (chosen : R → Label)
    (i : N5Product X Λ R I) : ℂ :=
  if ∀ k, box k (i.2.2 k) = chosen k then 1 else 0

def n5BoxProjection (X Λ : Type) (box : R → I → Label) (chosen : R → Label) :
    Module.End ℂ (N5Product X Λ R I → ℂ) where
  toFun x i := n5BoxMask box chosen i * x i
  map_add' := by intro x y; funext i; exact mul_add _ _ _
  map_smul' := by intro c x; funext i; exact mul_left_comm _ c (x i)

variable (X Λ) [Fintype X] [Fintype Λ] [Fintype R] [Fintype I]
    (box : R → I → Label) (chosen : R → Label)
    (M : R → Shift → Matrix I I ℂ)
    (zero : ∀ r a i j, box r i ≠ box r j → M r a i j = 0)

include zero in
theorem n5CommonBoxProjection :
    let B := n5CommonBox X Λ box chosen
    let P := n5BoxProjection X Λ box chosen
    let shift := fun r a => (n5Lift X Λ r (M r a)).mulVecLin
    P.comp P = P ∧ LinearMap.range P = B ∧
    (∀ x, x ∈ LinearMap.range P ↔ ∀ k i, box k (i.2.2 k) ≠ chosen k → x i = 0) ∧
    (∀ x, P x = x ↔ x ∈ B) ∧
    (∀ r a, P.comp (shift r a) = (shift r a).comp P) ∧
    (∀ r a, ∀ x ∈ B, shift r a x ∈ B) := by
  intro B P shift
  have lands (x) : P x ∈ B := by
    intro k i h
    change n5BoxMask box chosen i * x i = 0
    have bad : ¬ ∀ j, box j (i.2.2 j) = chosen j := fun e => h (e k)
    rw [n5BoxMask,if_neg bad,zero_mul]
  have fixed (x) : P x = x ↔ x ∈ B := by
    constructor
    · intro h
      simpa only [h] using lands x
    · intro hx
      funext i
      change n5BoxMask box chosen i * x i = x i
      unfold n5BoxMask
      split
      · exact one_mul _
      · rename_i h
        obtain ⟨k,hk⟩ := not_forall.mp h
        have hz : x i = 0 := hx k i hk
        rw [hz,mul_zero]
  have image : LinearMap.range P = B := by
    apply SetLike.ext
    intro x
    constructor
    · rintro ⟨y,rfl⟩
      exact lands y
    · intro hx
      exact ⟨x,(fixed x).mpr hx⟩
  obtain ⟨own,other⟩ := n5LiftBlockZero X Λ box M zero
  have commute (r : R) (a : Shift) : P.comp (shift r a) = (shift r a).comp P := by
    apply LinearMap.ext
    intro x
    funext i
    let A := n5Lift X Λ r (M r a)
    change n5BoxMask box chosen i * (∑ j, A i j * x j) =
      ∑ j, A i j * (n5BoxMask box chosen j * x j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hz : A i j = 0
    · rw [hz,zero_mul,zero_mul,mul_zero]
    have same (k : R) : box k (i.2.2 k) = box k (j.2.2 k) := by
      by_contra h
      apply hz
      by_cases eq : k = r
      · subst k
        exact own r a i j h
      · exact other r a k eq i j h
    have hm : n5BoxMask box chosen i = n5BoxMask box chosen j := by
      unfold n5BoxMask
      by_cases hi : ∀ k, box k (i.2.2 k) = chosen k
      · have hj : ∀ k, box k (j.2.2 k) = chosen k :=
          fun k => (same k).symm.trans (hi k)
        rw [if_pos hi, if_pos hj]
      · have hj : ¬ ∀ k, box k (j.2.2 k) = chosen k :=
          fun h => hi (fun k => (same k).trans (h k))
        rw [if_neg hi, if_neg hj]
    rw [hm,mul_left_comm]
  refine ⟨LinearMap.ext fun x => (fixed (P x)).mpr (lands x),image,?_,fixed,commute,?_⟩
  · intro x
    rw [image] <;> rfl
  · intro r a x hx
    apply (fixed _).mp
    change (P.comp (shift r a)) x = _
    rw [commute,LinearMap.comp_apply,(fixed x).mpr hx]


include zero in
/-- Every station acts on the same support submodule. Its correction takes
values in the full product space, including when no main word is present. -/
theorem n5CommonBoxStation
    (coupling : Bool → Module.End ℂ (N5Product X Λ R I → ℂ))
    (hc : ∀ b, ∀ x ∈ n5CommonBox X Λ box chosen,
      coupling b x ∈ n5CommonBox X Λ box chosen)
    (budget s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * budget)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (R × Shift)))
    (weight : ∀ i, Fin (count i) → ℂ)
    (D : Fin s → Module.End ℂ (N5Product X Λ R I → ℂ)) :
    let B := n5CommonBox X Λ box chosen
    let P := n5BoxProjection X Λ box chosen
    let shift := fun r a => (n5Lift X Λ r (M r a)).mulVecLin
    P.comp P = P ∧ LinearMap.range P = B ∧
    (∀ x, x ∈ LinearMap.range P ↔ ∀ k i, box k (i.2.2 k) ≠ chosen k → x i = 0) ∧
    (∀ r a, P.comp (shift r a) = (shift r a).comp P) ∧
    ∃ hs : ∀ r a, ∀ x ∈ B, shift r a x ∈ B,
    let main := fun i j => weight i j • boxWord1712 B
      (fun b => restrictBox1720 B (coupling b) (hc b))
      (fun r a => restrictBox1720 B (shift r a) (hs r a)) (word i j)
    let ambient := fun i j => weight i j •
      ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod
    ∃ term : ∀ i, Option (Fin (count i)) → (B →ₗ[ℂ] (N5Product X Λ R I → ℂ)),
      (∀ i, term i none = (D i).comp B.subtype) ∧
      (∀ i j, term i (some j) = B.subtype.comp (main i j)) ∧
      (∀ i j, term i (some j) = (ambient i j).comp B.subtype) ∧
      (∀ i, (∑ j, term i j) = (D i).comp B.subtype +
        ∑ j, (ambient i j).comp B.subtype) ∧
      (∀ i (x : B), (∑ j, term i j) x = D i (B.subtype x) +
        ∑ j, weight i j •
          ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod (B.subtype x)) ∧
      (∀ i, count i = 0 → (∑ j, term i j) = (D i).comp B.subtype) ∧
      (∀ i, Fintype.card (Option (Fin (count i))) ≤ 3 * budget + 1) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * budget + 1)^s := by
  intro B P shift
  obtain ⟨idem,image,pointwise,_,commute,hs⟩ :=
    n5CommonBoxProjection X Λ box chosen M zero
  refine ⟨idem,image,pointwise,commute,hs,?_⟩
  exact n5AmbientStationCorrection B coupling shift hc hs budget s count hn word weight D

#print axioms n5CommonBoxProjection
#print axioms n5CommonBoxStation
end
end Q484.Tensor
