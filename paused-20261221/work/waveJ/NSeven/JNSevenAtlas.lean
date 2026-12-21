import Mathlib

namespace Q484.AddGauss

theorem n7_uniform_atlas {I : Type*} [Finite I] (P : I → ℝ → ℝ → Prop)
    (restrict : ∀ i B r B' r', B ≤ B' → 0 < r' → r' ≤ r → P i B r → P i B' r')
    (localBound : ∀ i, ∃ B r, 0 < B ∧ 0 < r ∧ P i B r)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ B r, 0 < B ∧ 0 < r ∧ r < δ ∧ ∀ i, P i B r := by
  classical
  letI := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ B r, 0 < B ∧ 0 < r ∧ r < δ ∧ ∀ i ∈ s, P i B r by
    obtain ⟨B,r,hB,hr,hd,H⟩ := this Finset.univ
    exact ⟨B,r,hB,hr,hd,fun i => H i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,δ/2,one_pos,by positivity,by linarith,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B,r,hB,hr,hd,H⟩ := ih
    obtain ⟨C,t,_,ht,Ht⟩ := localBound i
    have hp := lt_min hr ht
    refine ⟨max B C,min r t,hB.trans_le (le_max_left _ _),hp,
      lt_of_le_of_lt (min_le_left _ _) hd,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact restrict _ _ _ _ _ (le_max_right _ _) hp (min_le_right _ _) Ht
    · exact restrict _ _ _ _ _ (le_max_left _ _) hp (min_le_left _ _) (H j hj)

end Q484.AddGauss
