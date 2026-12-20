import Q484.Katz.Entry77JetTargetField
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial
open scoped Classical
set_option maxHeartbeats 2400000
variable {F L : Type} [Field F] [Field L] [Algebra L F] {d : ℕ}

theorem entry77JetVelocity_degree (a : Frame Entry77Labels L) (i : Entry77Axes) (b : Fin 2) :
    (entry77JetVelocity (F:=F) a i b).totalDegree ≤ 1 := by
  rcases i with ⟨_|⟨⟩,i⟩
  · simp [entry77JetVelocity]
  · simp only [entry77JetVelocity]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    exact (totalDegree_mul _ _).trans (by simp)

theorem entry77JetTargetField_degree (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (j : Fin d) (t : Entry77Aug) :
    (entry77JetTargetField (F:=F) g₂ a j t).totalDegree ≤ 3 := by
  rcases t with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,b⟩,_⟩)⟩ | k
  · simp [entry77JetTargetField]
  · simp [entry77JetTargetField]
  · let s := match i.1 with | none => entry77JetOrder r | some _ => r
    let w := fun t => X (Sum.inl (entry77JetSlot i t) : Entry77Aug) (R:=F)
    let u := entry77JetVelocity (F:=F) (a j) i
    have hu : ∀ b, (u b).totalDegree ≤ 1 := entry77JetVelocity_degree (a j) i
    have hw (t) : (w t).totalDegree = 1 := totalDegree_X
    have hwu : (w 0 * u 0).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add (hw _).le (hu _))
    change (if s = 0 then w 1 * u 0
      else if s = 1 then (6 * w 0 ^ 2 - C (algebraMap L F (g₂ i)/2)) * u 0
      else w 0 * u 0 + u 1).totalDegree ≤ 3
    split_ifs
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hw _).le (hu _)).trans (by decide))
    · refine (totalDegree_mul _ _).trans (Nat.add_le_add (show _ ≤ 2 from ?_) (hu 0))
      refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      have hc : (6 : MvPolynomial Entry77Aug F).totalDegree = 0 := by
        simpa using (totalDegree_C (σ:=Entry77Aug) (6:F))
      refine (totalDegree_mul _ _).trans ?_
      rw [hc,zero_add,pow_two]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (hw _).le (hw _).le)
    · exact (totalDegree_add _ _).trans (max_le (hwu.trans (by decide)) ((hu 1).trans (by decide)))
  · exact Empty.elim b
  · simp [entry77JetTargetField]
#print axioms entry77JetTargetField_degree
end Q484.Katz
