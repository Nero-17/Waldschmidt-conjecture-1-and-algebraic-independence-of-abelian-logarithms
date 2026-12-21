import Q484.HeightComplex.MarkedContour

namespace Q484.Height.FW
open scoped Classical
set_option maxHeartbeats 900000
variable {P : Periods} {S : Finset ℂ} {r : ℝ} {F G : ℂ → ℂ} {z w c d : ℂ}

private theorem reverseOff {x y : ℂ} (h : offOrbit P x y) : offOrbit P y x := by
  intro k e
  apply h (-k)
  simp [period] at e ⊢
  linear_combination -e

private theorem noSelfOrbit (P : Periods) (z : ℂ) : ¬ offOrbit P z z :=
  fun h => h 0 (by simp [period])

private theorem offMember {x y : ℂ} (h : offMarks P S x) (hy : y ∈ S) : offOrbit P y x :=
  reverseOff (h y hy)

theorem extraRepresentatives (_hr : 0 < r) (hf : extraPole P S r F z c)
    (hg : extraPole P S r G w d) :
    ∃ T : Finset ℂ, (∀ x ∈ T, away P S (4*r) x) ∧
      (∀ x ∈ T, ∀ y ∈ T, ∀ k, x-y = period P k → x=y) ∧
      (∀ x, offMarks P S x → offMarks P T x → offOrbit P z x ∧ offOrbit P w x) ∧
      (∑ x ∈ T, if offOrbit P z x then 0 else c) = c ∧
      (∑ x ∈ T, if offOrbit P w x then 0 else d) = d := by
  rcases hf.1 with hz | ⟨hz,rfl⟩ <;> rcases hg.1 with hw | ⟨hw,rfl⟩
  · by_cases h : offOrbit P z w
    · have h' := reverseOff h
      have ne : z ≠ w := by rintro rfl; exact noSelfOrbit P z h
      refine ⟨{z,w},?_,?_,fun x _ hx => ⟨offMember hx (by simp),offMember hx (by simp)⟩,?_,?_⟩
      · simp [hz,hw]
      · intro x hx y hy k e
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · rfl
        · exact (h k e).elim
        · exact (h' k e).elim
        · rfl
      · simp [ne,h,noSelfOrbit]
      · simp [ne,h',noSelfOrbit]
    · have h' : ¬ offOrbit P w z := fun e => h (reverseOff e)
      refine ⟨{z},by simp [hz],by simp,?_,by simp [noSelfOrbit],by simp [h']⟩
      intro x _ hx
      have ho : offOrbit P z x := offMember hx (by simp)
      refine ⟨ho,?_⟩
      unfold offOrbit at h
      push Not at h
      obtain ⟨k,hk⟩ := h
      intro j hj
      apply ho (k+j)
      simp [period] at hk hj ⊢
      linear_combination hk + hj
  · exact ⟨{z},by simp [hz],by simp,fun x hx ht =>
      ⟨offMember ht (by simp),offMember hx hw⟩,by simp [noSelfOrbit],by simp⟩
  · exact ⟨{w},by simp [hw],by simp,fun x hx ht =>
      ⟨offMember hx hz,offMember ht (by simp)⟩,by simp,by simp [noSelfOrbit]⟩
  · exact ⟨∅,by simp,by simp,fun x hx _ =>
      ⟨offMember hx hz,offMember hx hw⟩,by simp,by simp⟩

#print axioms extraRepresentatives
end Q484.Height.FW
