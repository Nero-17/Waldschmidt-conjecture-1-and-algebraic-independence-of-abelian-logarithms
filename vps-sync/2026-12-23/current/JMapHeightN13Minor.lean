import Q484.Stopping.Minor
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace Q484.OneEquation
open Q484.Stopping
open scoped Classical

theorem n13Minor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hz : A.det ≠ 0) (b c : ℕ) (hc : n.factorial ≤ 2 ^ c)
    (h : ∀ i j, (A i j).natAbs ≤ 2 ^ b)
    (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    ∃ bad ⊆ S, bad.card ≤ c + b * n ∧
      S.card ≤ (S \ bad).card + (c + b * n) ∧
      ∀ p ∈ S \ bad, Nat.Prime p ∧
        ((Int.castRingHom (ZMod p)).mapMatrix A).det ≠ 0 ∧
        ∀ x y : Fin n → ZMod p, ∀ j, x j ≠ y j →
          ((Int.castRingHom (ZMod p)).mapMatrix A).mulVec x ≠
          ((Int.castRingHom (ZMod p)).mapMatrix A).mulVec y := by
  let bad := S.filter (fun p => ((Int.castRingHom (ZMod p)).mapMatrix A).det = 0)
  have sub : bad ⊆ S := Finset.filter_subset _ _
  have count := stopping_reduced_minor_count A hz b c hc h bad
    (fun p hbad => hp p (sub hbad)) (fun _ hbad => (Finset.mem_filter.mp hbad).2)
  refine ⟨bad,sub,count,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset sub]
    omega
  intro p hgood
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hgood
  letI : Fact p.Prime := ⟨hp p hs⟩
  have hd : ((Int.castRingHom (ZMod p)).mapMatrix A).det ≠ 0 :=
    fun hzero => hn (Finset.mem_filter.mpr ⟨hs,hzero⟩)
  refine ⟨hp p hs,hd,?_⟩
  intro x y j hj he
  exact hj (congrFun (Matrix.mulVec_injective_of_det_ne_zero hd he) j)

#print axioms n13Minor
end Q484.OneEquation
