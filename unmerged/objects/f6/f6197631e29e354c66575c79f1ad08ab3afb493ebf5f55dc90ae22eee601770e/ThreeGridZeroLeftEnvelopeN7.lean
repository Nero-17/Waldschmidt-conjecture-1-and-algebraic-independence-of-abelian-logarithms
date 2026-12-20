import Q484.MixedFull.ProductJet
import Q484.Local.CoefficientHeight

namespace Q484.Crystal.NeroFirstCopy
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem threeGridZeroLeftEnvelopeN7 {K G R W : Type} [Field K] [NumberField K]
    [DecidableEq G] {d J : ℕ} (values : R → W → G → (Fin d → ℕ) → K)
    (H : ℝ)
    (joint : jointEnvelope (K := K)
      (fun z => ∃ r w y a, (∑ t, a t) ≤ J ∧ values r w y a = z) (H * Real.log 2))
    (size : ∀ r w (τ : K →+* ℂ) y a, (∑ t, a t) ≤ J →
      ‖τ (values r w y a)‖ ≤ (2 : ℝ)^H) :
    let left := fun r w => productJet J (values r w)
    jointEnvelope (K := K) (fun z => ∃ r w i j, left r w i j = z) (H * Real.log 2) ∧
    ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2 : ℝ)^H := by
  intro left
  have entry (r : R) (w : W) (i j : JetIndex d J × G) :
      left r w i j = 0 ∨ ∃ y a, (∑ t, a t) ≤ J ∧ values r w y a = left r w i j := by
    simp only [left, productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
    split
    · right
      refine ⟨_, _, ?_, rfl⟩
      refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
      exact (Nat.le_succ _).trans i.1.property
    · exact Or.inl rfl
  obtain ⟨f,a,hf,ha,fin,inf,cost⟩ := joint
  refine ⟨⟨f,a,hf,ha,?_,?_,cost⟩,?_⟩
  · rintro v _ ⟨r,w,i,j,rfl⟩
    rcases entry r w i j with hz | ⟨y,b,hb,he⟩
    · rw [hz, map_zero]
      exact (Real.exp_pos _).le
    · exact fin v _ ⟨r,w,y,b,hb,he⟩
  · rintro v _ ⟨r,w,i,j,rfl⟩
    rcases entry r w i j with hz | ⟨y,b,hb,he⟩
    · rw [hz, map_zero, norm_zero]
      exact (Real.exp_pos _).le
    · exact inf v _ ⟨r,w,y,b,hb,he⟩
  · intro r w τ i j
    rcases entry r w i j with hz | ⟨y,b,hb,he⟩
    · rw [hz, map_zero, norm_zero]
      positivity
    · rw [← he]
      exact size r w τ y b hb

#print axioms threeGridZeroLeftEnvelopeN7
end Q484.Crystal.NeroFirstCopy
