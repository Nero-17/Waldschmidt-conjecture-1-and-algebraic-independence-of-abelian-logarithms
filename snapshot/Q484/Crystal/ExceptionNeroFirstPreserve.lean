import Q484.Crystal.ExceptionNeroFirstSupport
import Q484.Crystal.ExceptionNeroFirstArrow

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open Classical Q484.Tensor
variable {I J K : Type} [Field K] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)

theorem preserve_support (A : Matrix (Fin d) (Fin d) K)
    (hA : ∀ (l : Label I J) (a : Coord I J) (b : Fin 2),
      Sum.inr (l, bit a) ≠ a → A (e a) (e (.inr (l,b))) = 0)
    (y : (Fin k → Fin d) → K) (hy : ∀ t, ¬ selected w first e t → y t = 0) :
    ∀ t, ¬ selected w first e t → (tensorMatrix k A).mulVec y t = 0 := by
  intro t ht
  change (∑ u, (∏ s, A (t s) (u s)) * y u) = 0
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : selected w first e u
  · obtain ⟨j,b,hb⟩ := hu
    have hn : address w first j (bit ∘ (e.symm ∘ t)) ≠ e.symm ∘ t :=
      fun h => ht ⟨j,_,h.symm⟩
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hn
    have hz := hA (copy w first j s) (e.symm (t s)) (b s) hs
    have hu' : e.symm (u s) = Sum.inr (copy w first j s,b s) := congrFun hb s
    rw [← hu', e.apply_symm_apply, e.apply_symm_apply] at hz
    rw [Finset.prod_eq_zero (Finset.mem_univ s) hz, zero_mul]
  · rw [hy u hu, mul_zero]

def receiveMatrix (c : K) (G : Label I J → Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun a b => match e.symm a, e.symm b with
    | .inl _, .inl _ => c
    | .inr (l,i), .inr (m,j) => if l = m then G m i j else 0
    | _, _ => 0

theorem receive_preserve (c : K) (G : Label I J → Matrix (Fin 2) (Fin 2) K)
    (y : (Fin k → Fin d) → K) (hy : ∀ t, ¬ selected w first e t → y t = 0) :
    ∀ t, ¬ selected w first e t →
      (tensorMatrix k (receiveMatrix e c G)).mulVec y t = 0 := by
  refine preserve_support w first e _ ?_ y hy
  rintro l (a | ⟨m,i⟩) b h
  · simp [receiveMatrix]
  · have hn : m ≠ l := by
      intro he
      subst m
      exact h rfl
    simp [receiveMatrix, hn]

theorem receive_range [Fintype J] (c : K) (G : Label I J → Matrix (Fin 2) (Fin 2) K)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (hB : ∀ j, Function.Surjective (localTensor w B j).mulVec)
    (y : (Fin k → Fin d) → K) (hy : y ∈ LinearMap.range (firstA w first B e)) :
    (tensorMatrix k (receiveMatrix e c G)).mulVec y ∈
      LinearMap.range (firstA w first B e) :=
  (firstA_range_iff w first B e hB _).mpr
    (receive_preserve w first e c G y ((firstA_range_iff w first B e hB y).mp hy))

end
end Q484.Crystal.NeroFirstCopy
