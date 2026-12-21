import JV10WordDefect1802
namespace Q484.Tensor
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem sumDefect1812 (A B : Module.End K V) :
    finrank K (LinearMap.range (A + B)) ≤
      finrank K (LinearMap.range A) + finrank K (LinearMap.range B) := by
  have h : LinearMap.range (A + B) ≤ LinearMap.range A ⊔ LinearMap.range B := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono h).trans ((Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq _ _).le)

theorem weightedRank1812 {ι : Type*} (I : Finset ι) (w : ι → K) (A : ι → Module.End K V) :
    finrank K (LinearMap.range (∑ i ∈ I, w i • A i)) ≤
      ∑ i ∈ I, finrank K (LinearMap.range (A i)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have hzero : LinearMap.range (0 : Module.End K V) ≤ (⊥ : Submodule K V) := by
      rintro _ ⟨x,rfl⟩
      change (0 : Module.End K V) x = 0
      rfl
    exact (Submodule.finrank_mono hzero).trans (by simp)
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have h : LinearMap.range (w i • A i) ≤ LinearMap.range (A i) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨w i • x,by rw [map_smul,LinearMap.smul_apply]⟩
    exact (sumDefect1812 _ _).trans (Nat.add_le_add (Submodule.finrank_mono h) ih)

theorem stationDefect1812 {Register Shift ι : Type*} (box : Submodule K V)
    (c d : Bool → Module.End K box)
    (s t : Register → Shift → Module.End K box)
    (I : Finset ι) (w : ι → K) (word : ι → List (Bool ⊕ (Register × Shift)))
    (A B : Module.End K box) :
    finrank K (LinearMap.range
      ((A + ∑ i ∈ I, w i • boxWord1712 box c s (word i)) -
       (B + ∑ i ∈ I, w i • boxWord1712 box d t (word i)))) ≤
      finrank K (LinearMap.range (A - B)) +
      ∑ i ∈ I, ((word i).map (fun j => finrank K (LinearMap.range
        (Sum.elim c (fun u : Register × Shift => s u.1 u.2) j -
         Sum.elim d (fun u : Register × Shift => t u.1 u.2) j)))).sum := by
  have he :
      (A + ∑ i ∈ I, w i • boxWord1712 box c s (word i)) -
      (B + ∑ i ∈ I, w i • boxWord1712 box d t (word i)) =
      (A - B) + ∑ i ∈ I, w i •
        (boxWord1712 box c s (word i) - boxWord1712 box d t (word i)) := by
    rw [add_sub_add_comm,← Finset.sum_sub_distrib]
    apply congrArg (fun z : Module.End K box => (A-B) + z)
    refine Finset.sum_congr rfl ?_
    intro i _
    exact (smul_sub (w i) _ _).symm
  refine le_trans (le_of_eq (congrArg
    (fun z : Module.End K box => finrank K (LinearMap.range z)) he)) ?_
  refine (sumDefect1812 _ _).trans (Nat.add_le_add_left ?_ _)
  refine (weightedRank1812 I w
    (fun i => boxWord1712 box c s (word i) - boxWord1712 box d t (word i))).trans ?_
  exact Finset.sum_le_sum fun i _ => boxWordDefect1802 box c d s t (word i)
end Q484.Tensor
