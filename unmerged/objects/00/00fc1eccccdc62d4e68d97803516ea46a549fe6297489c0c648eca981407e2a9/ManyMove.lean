import Q484.CrystalFull.ManyApprox
import Q484.JointCrystal.ManyNode

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull
variable {σ : Type} [DecidableEq σ] [Fintype σ]

theorem manyMoveError {h : ℕ} (s : σ) (M : Frame ℂ) {C ε : ℝ}
    (hc : 1 ≤ C) (hm : ∀ i j, ‖M i j‖ ≤ C)
    (x y : Words σ h → ℂ) (he : ∀ i, ‖x i - y i‖ ≤ ε) (i : Words σ h) :
    ‖tensorOp (2*h) (leftAt s M) x i - tensorOp (2*h) (leftAt s M) y i‖ ≤
      (Fintype.card (Words σ h) : ℝ) * C^(2*h) * ε := by
  have hb (i j : Letter σ) : ‖leftAt s M i j‖ ≤ C := by
    simp only [leftAt, leftFamily, Matrix.of_apply, oneFactor]
    split
    · split
      · exact hm _ _
      · rw [Matrix.one_apply]
        split <;> simp <;> linarith
    · rw [norm_zero]; linarith
  unfold tensorOp
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Words σ h, C^(2*h)*ε := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_sub,norm_mul,norm_prod]
      refine mul_le_mul ?_ (he j) (norm_nonneg _) (pow_nonneg (by linarith) _)
      simpa using Finset.prod_le_prod
        (s := Finset.univ) (f := fun t : Fin (2*h) => ‖leftAt s M (i t) (j t)‖)
        (g := fun _ => C) (fun _ _ => norm_nonneg _) (fun _ _ => hb _ _)
    _ = _ := by simp [mul_assoc]

set_option maxHeartbeats 800000 in
theorem manyMoveApprox {h : ℕ} (F : Frame ℂ) (U B : σ → Frame ℂ)
    (hf : F.det ≠ 0) (he : ∀ i, F.det = (U i).det) (hb : ∀ i, (B i).det = 1)
    (W : Submodule ℂ (Words σ h → ℂ))
    (stable : ∀ s : σ, ∀ M : Frame ℂ, M.det = 1 → ∀ x ∈ W, tensorOp (2*h) (leftAt s M) x ∈ W)
    {C ε : ℝ} (hc : 1 ≤ C) (hm : ∀ s i j, ‖(F * B s * (U s)⁻¹) i j‖ ≤ C)
    (x : Words σ h → ℂ) (hx : x ∈ W)
    (err : ∀ i, ‖x i - pairColumn h F U i‖ ≤ ε) :
    ∃ y ∈ W, ∀ i, ‖y i - pairColumn h F (fun s => F * B s) i‖ ≤
      ((Fintype.card (Words σ h) : ℝ)*C^(2*h))^Fintype.card σ * ε := by
  let A (s : Finset σ) := fun i => if i ∈ s then F * B i else U i
  have patch (s : Finset σ) :
      ∃ y ∈ W, ∀ i, ‖y i - pairColumn h F (A s) i‖ ≤
        ((Fintype.card (Words σ h) : ℝ)*C^(2*h))^s.card * ε := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,by simpa [A] using err⟩
    | @insert i s hi ih =>
      obtain ⟨y,hy,ey⟩ := ih
      let M := F * B i * (U i)⁻¹
      have hu : (U i).det ≠ 0 := (he i) ▸ hf
      obtain ⟨hd,hmul⟩ := pureTransport F (U i) (B i) (he i) hu (hb i)
      have eq : Function.update (A s) i (M * A s i) = A (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [A,M,hi,hmul]
        · simp [A,hj,Function.update_of_ne]
      refine ⟨_,stable i M hd y hy,?_⟩
      intro j
      have t := manyMoveError i M hc (hm i) y _ ey j
      have hp : tensorOp (2*h) (leftAt i M) (pairColumn h F (A s)) =
          pairColumn h F (A (insert i s)) := by
        change tensorOp (2*h) (leftAt i M) (tensorPower (2*h) (pairEntry F (A s))) = _
        rw [tensorOp_power,left_entry,eq]
        rfl
      rw [hp] at t
      rw [Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
      exact t
  simpa [A] using patch Finset.univ

end Q484.JointCrystal

