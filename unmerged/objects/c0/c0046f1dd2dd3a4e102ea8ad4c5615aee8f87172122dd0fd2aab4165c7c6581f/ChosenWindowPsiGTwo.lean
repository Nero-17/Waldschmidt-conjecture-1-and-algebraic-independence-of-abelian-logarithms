import Q484.HeightFull.ChosenWindowPsiCubicDerivative
import Q484.HeightFull.ChosenWindowPsiCubic
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)] {i : I}
    {D : EllipticChart J} {P : FW.Periods} {Λ quasi : ℤ × ℤ →+ ℂ}
    {L F : Type} [Field L] [Field F] [Algebra L F] [Algebra F ℂ] {g₂ g₃ : L}

theorem WindowChart.psiNonbranch (C : WindowChart D P Λ quasi i (markedShort g₂ g₃) F) :
    ∃ z, D.S z ≠ 0 ∧ D.Y z ≠ 0 := by
  have hnΛ : ¬Function.Surjective Λ := by
    intro h
    have h' : (Set.univ : Set ℂ).Countable := h.range_eq ▸ Set.countable_range Λ
    exact not_countable (Set.countable_univ_iff.mp h')
  unfold Function.Surjective at hnΛ
  obtain ⟨z,hz⟩ := not_forall.mp hnΛ
  have hn : C.u z ≠ 0 := fun h => hz ((C.exactness z).mp h)
  have hh : C.u (z/2) + C.u (z/2) ≠ 0 := by rw [← map_add,add_halves]; exact hn
  have hs : D.S (z/2) ≠ 0 := fun h => hh (by rw [(C.zeroes _).mp h,zero_add])
  refine ⟨z/2,hs,?_⟩
  intro hy
  obtain ⟨he,heq⟩ := C.aff _ hs
  apply hh
  rw [heq]
  apply Point.add_self_of_Y_eq
  simp [negY,markedShort,hy,WeierstrassCurve.baseChange,WeierstrassCurve.map]

theorem WindowChart.psiG₂ (C : WindowChart D P Λ quasi i (markedShort g₂ g₃) F) :
    algebraMap F ℂ (algebraMap L F g₂) = D.g₂ := by
  obtain ⟨z,hz,hy⟩ := C.psiNonbranch
  exact psiChart_g₂_of_cubic D _ _ C.psiCubic_comp hz hy

#print axioms WindowChart.psiG₂
end Q484.HeightFull
