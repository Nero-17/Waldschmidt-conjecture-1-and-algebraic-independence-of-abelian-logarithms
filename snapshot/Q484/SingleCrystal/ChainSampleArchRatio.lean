import Q484.HeightFull.MarkedArchCurvePhysical
import Q484.HeightFull.MarkedArchRatio
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {L I : Type} [Field L] [NumberField L] [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]

theorem curveSampleArchRatio (g₂ g₃ : L) (u t : ∀ i, K i → L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    {N : ℕ} [NeZero N] (τ : F →+* ℂ) (m : ZMod N)
    (Q : I → Point ((markedShort g₂ g₃).baseChange F))
    (P : ∀ i, K i → Point ((markedShort g₂ g₃).baseChange F)) (B : I → F) (c : ∀ i, K i → F)
    (ok : Prop) (r A : ℝ), 0 ≤ r → 4*(C+r) ≤ A →
    let a := gridPhysical (markedShort g₂ g₃) m.val N Q P B c
    (∀ i j, (2:ℕ) • P i j ≠ 0) →
    (∀ i j, markedX (P i j) = algebraMap L F (u i j)) →
    (∀ i j, markedY (P i j) = algebraMap L F (t i j)) →
    (∀ i, Q i ≠ 0 ∧ ‖τ (markedX (Q i))‖ ≤ Real.exp r ∧ ∀ j,
      Q i + P i j ≠ 0 ∧ Q i - P i j ≠ 0 ∧
      ‖τ (markedX (Q i + P i j))‖ ≤ Real.exp r ∧
      ‖τ (markedX (Q i - P i j))‖ ≤ Real.exp r) →
    (∀ i, ‖τ (B i)‖ ≤ Real.exp A) →
    (∀ i j, ‖τ (a.Y i j)‖ ≤ Real.exp A ∧ ‖τ ((a.Y i j)⁻¹)‖ ≤ Real.exp A) →
    ∀ i, ‖τ (ratio (point ok a) i)‖ ≤ Real.exp A := by
  obtain ⟨C,hC,h⟩ := markedArchCurvePhysical g₂ g₃ u t
  refine ⟨C,hC,?_⟩
  intro F _ _ _ N _ τ m Q P B c ok r A hr hA a hn hu ht hx hB hY
  have hg : Good Q P := fun i => ⟨(hx i).1,fun j =>
    ⟨fun he => ((hx i).2.2 j).2.1 (sub_eq_zero.mpr he),
     fun he => ((hx i).2.2 j).1 (add_eq_zero_iff_eq_neg.mpr he)⟩⟩
  have hc := h F r hr τ m.val N Q P B c hg hn hu ht (fun i => (hx i).2.1)
    (fun i j => ((hx i).2.2 j).2.2.1) (fun i j => ((hx i).2.2 j).2.2.2)
  have ha : 0 ≤ A := by linarith
  have he := Real.exp_le_exp.mpr hA
  exact markedArchPoint τ ha ok a fun _ =>
    ⟨markedArchScalar τ m ha,hB,
      fun i => (hc (a.W i) (.inl ⟨i,rfl⟩)).trans he,
      fun i => (hc (a.W' i) (.inr (.inl ⟨i,rfl⟩))).trans he,
      fun i j => (hc ((a.W i - a.U i j)⁻¹) (.inr (.inr ⟨i,j,rfl⟩))).trans he,
      fun i j => (hY i j).1,fun i j => (hY i j).2⟩
#print axioms curveSampleArchRatio
end Q484.JointCrystal
