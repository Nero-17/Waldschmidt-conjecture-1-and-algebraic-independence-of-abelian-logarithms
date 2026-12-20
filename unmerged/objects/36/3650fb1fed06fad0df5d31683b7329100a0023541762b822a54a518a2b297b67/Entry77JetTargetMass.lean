import Q484.Katz.Entry77JetTargetMassField
import Q484.Katz.Entry77JetTargetDegree

namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Signed.Direct MvPolynomial
open Q484.HeightGrid Q484.Smooth
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra L F]
    (σ : F →ₐ[ℚ] ℂ) {d : ℕ}

theorem entry77JetTargetMass (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (q : MvPolynomial Entry77Vars F) (R B J D : ℕ) {A G H : ℝ}
    (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 1 ≤ B)
    (hd : q.totalDegree ≤ D) (hq : nodeMass σ 1 q ≤ H)
    (hs : ∀ j, ‖σ (algebraMap L F (a j).scalar)‖ ≤ A)
    (hz : ∀ j i, ‖σ (algebraMap L F ((a j).z i))‖ ≤ A)
    (ht : ∀ j i, ‖σ (algebraMap L F ((a j).t i))‖ ≤ A)
    (hg : ∀ i, ‖σ (algebraMap L F (g₂ i))‖ ≤ G)
    (hx : ‖σ v.X‖ ≤ (B:ℝ)) (hw : ∀ i, ‖σ (v.W i)‖ ≤ (B:ℝ))
    (hw' : ∀ i, ‖σ (v.W' i)‖ ≤ (B:ℝ)) (hb : ∀ i, ‖σ (v.B i)‖ ≤ (B:ℝ))
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    nodeMass σ R (entry77JetTargetPoly v g₂ a q k) ≤
      (((d:ℝ)+1)*(1+Fintype.card Entry77Aug * ((6+G)*(2*A)) * ((D+J*3:ℕ):ℝ)))^J * H *
        ((max R B:ℕ):ℝ)^(D+J*3) := by
  have hi (t : Entry77Vars) : ‖σ (entry77JetTargetInitial v t)‖ ≤ (B:ℝ) := by
    rcases t with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,l⟩,_⟩)⟩
    · simp [entry77JetTargetInitial,hB]
    · exact hx
    · have aux (s : Fin 3) : ‖σ (![v.W i,v.W' i,v.B i] s)‖ ≤ (B:ℝ) := by
        fin_cases s
        · exact hw i
        · exact hw' i
        · exact hb i
      simp only [entry77JetTargetInitial]
      exact aux _
    · exact Empty.elim l
  have hp : nodeMass σ 1 (rename (Sum.inl (β:=Fin 2 × Fin 2)) q) ≤ H := by
    rw [jetNodeRename σ _ Sum.inl_injective]
    exact hq
  have hm := finalJetSpecializedWordMass σ (entry77JetTargetField g₂ a) (rename Sum.inl q)
    (entry77JetTargetInitial v) R B J D 3 H ((6+G)*(2*A)) ((totalDegree_rename_le _ _).trans hd)
    (entry77JetTargetField_degree (F:=F) g₂ a) (by positivity) hp
    (entry77JetTargetFieldMass σ g₂ a hA hG hs hz ht hg) hi k hk
  rw [max_eq_left hB] at hm
  exact hm

#print axioms entry77JetTargetMass
end Q484.Katz
