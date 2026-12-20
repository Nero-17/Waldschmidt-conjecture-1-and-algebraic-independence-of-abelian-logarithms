import Q484.Smooth.GlobalShiftLetter
namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem manyNodeJetMul {I T : Type} [Fintype I] [DecidableEq T] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (hS : ∀ a ∈ S, ∀ b, b ≤ a → b ∈ S)
    (e : I ≃ T × ↥S) (ψ φ : T → ℂ) (w z : Fin d → ℂ) :
    shiftedJet S e (Equiv.refl T) (stationJetCoeff ψ (fun _ => w)) *
      shiftedJet S e (Equiv.refl T) (stationJetCoeff φ (fun _ => z)) =
    shiftedJet S e (Equiv.refl T) (stationJetCoeff (ψ * φ) (fun _ => w + z)) := by
  ext i x
  rw [Matrix.mul_apply]
  simp only [shiftedJet,Matrix.of_apply,
    ]
  have mul_if (p q : Prop) [Decidable p] [Decidable q] (a b : ℂ) :
      (if p then a else 0) * (if q then b else 0) = if p ∧ q then a*b else 0 := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
  conv_lhs =>
    arg 2
    ext j
    rw [mul_if]
  rw [← Finset.sum_filter]
  by_cases h : (e i).1 = (Equiv.refl T) (e x).1 ∧ (e x).2.val ≤ (e i).2.val
  · rw [if_pos h]
    simp only [stationJetCoeff,Pi.mul_apply,Pi.add_apply]
    rw [← jetAddition w z ((e i).2.val - (e x).2.val), Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => (e j).2.val - (e x).2.val) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Iic.mpr (tsub_le_tsub_right (Finset.mem_filter.mp hj).2.1.2 _)
    · intro j hj k hk hsub
      have aj := (Finset.mem_filter.mp hj).2
      have ak := (Finset.mem_filter.mp hk).2
      apply e.injective
      refine Prod.ext (aj.2.1.trans ak.2.1.symm) (Subtype.ext ?_)
      rw [← tsub_add_cancel_of_le aj.2.2,hsub,tsub_add_cancel_of_le ak.2.2]
    · intro b hb
      have le : b + (e x).2.val ≤ (e i).2.val := by
        exact (add_le_add_left (Finset.mem_Iic.mp hb) _).trans_eq (tsub_add_cancel_of_le h.2)
      refine ⟨e.symm ((e x).1,⟨_,hS _ (e i).2.property _ le⟩),?_,?_⟩
      · rw [Finset.mem_filter,e.apply_symm_apply]
        exact ⟨Finset.mem_univ _,⟨h.1,le⟩,rfl,le_add_self⟩
      · rw [e.apply_symm_apply]
        exact add_tsub_cancel_right _ _
    · intro j hj
      have aj := (Finset.mem_filter.mp hj).2
      rw [aj.2.1,Equiv.refl_apply]
      have he : (e i).2.val - (e x).2.val - ((e j).2.val - (e x).2.val) =
          (e i).2.val - (e j).2.val := by
        funext l
        simp only [Pi.sub_apply]
        have hle : (e x).2.val l ≤ (e j).2.val l := aj.2.2 l
        omega
      have he' (l : Fin d) : ((e i).2.val - (e x).2.val) l - ((e j).2.val - (e x).2.val) l =
          ((e i).2.val - (e j).2.val) l := congrFun he l
      simp only [he']
      ac_rfl
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have a := (Finset.mem_filter.mp hj).2
    exact (h ⟨a.1.1.trans a.2.1,a.2.2.trans a.1.2⟩).elim

#print axioms manyNodeJetMul
end
end Q484.JointCrystal










