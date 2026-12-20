import Q484.Crystal.ExceptionNeroEvenQuaternion
import Q484.Crystal.ExceptionNeroEvenAnchor
import Q484.Crystal.ExceptionSingleOriginN6

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

/-- Two actual operators suffice. All polynomial degrees use a single
comparison and the same action on every occurrence of either operator. -/
theorem exceptionTwoOperatorsN6 (k : Type) [Field k] [CharZero k]
    {K α D : Type} [Field K] [CharZero K] [Algebra k K]
    (N : α → D → Frame K) (i : α)
    (B : Frame K) (det : B.det = 1) (d j : D)
    (z w : k) (hne : z ≠ w)
    (hc : B * N i d = !![algebraMap k K z,0;0,algebraMap k K w] * B)
    (hj : B * N i j = !![(0:K),1;-1,0] * B)
    (test : ∀ f : MvPolynomial (Fin 1 × Fin 3) k,
      ∀ a : Fin 5 → ℕ,
        eval (neroEvenEntry (fun _ : Fin 1 => fiveShears (fun l => (a l : k)))) f ≠ 0 →
        aeval (neroEvenEntry (fun _ : Fin 1 => B)) f ≠ 0) :
    3 ≤ Algebra.trdeg k (periodField k (endoEntries N) {i}) := by
  let F := periodField k (endoEntries N) {i}
  have mem (t : D) (r c : Fin 2) : N i t r c ∈ F := by
    apply IntermediateField.subset_adjoin
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
      ⟨Finset.mem_singleton_self i, ⟨(t,r,c), rfl⟩⟩⟩
  by_contra! low
  have low' : Algebra.trdeg k F < ((3 * 1 : ℕ) : Cardinal) := by simpa [F] using low
  obtain ⟨f,hzero,Y,_,hy⟩ := exceptionNeroEvenQuaternion k (fun _ : Fin 1 => B) F low'
    (fun _ => det) (algebraMap k K z) (algebraMap k K w) (F.algebraMap_mem z)
    (F.algebraMap_mem w) ((algebraMap k K).injective.ne hne)
    (fun _ => N i d) (fun _ => N i j) (fun _ => hc) (fun _ => hj)
    (fun _ => mem d) (fun _ => mem j)
  have hn : f ≠ 0 := by
    intro hz
    exact hy (by rw [hz, map_zero])
  obtain ⟨a,ha⟩ := exceptionNeroEvenAnchor f hn
  have he : (fun r : Fin 1 => fiveShears (fun l => (a r l : k))) =
      (fun _ : Fin 1 => fiveShears (fun l => (a 0 l : k))) := by
    funext r
    rw [Subsingleton.elim r 0]
  rw [he] at ha
  exact test f (a 0) ha hzero

#print axioms exceptionTwoOperatorsN6
end Q484.Crystal
