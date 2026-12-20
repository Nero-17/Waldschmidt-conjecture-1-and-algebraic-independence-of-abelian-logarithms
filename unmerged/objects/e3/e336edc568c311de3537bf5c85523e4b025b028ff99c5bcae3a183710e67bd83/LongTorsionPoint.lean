import Q484.HeightFull.LongBallStep
import Q484.HeightFull.LongBallIteration
import Q484.HeightFull.LongBallNorm
import Q484.Crystal.TraceSlopeCoordinate
namespace Q484.Height
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 2500000
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K)
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (h₃ : ‖W.a₃‖ ≤ 1)
    (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1)

include h₁ h₂ h₃ h₄ h₆ in
theorem longBallPointStep {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (P Q : W.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hy : affineCoords W P true ≠ 0) (hv : affineCoords W Q true ≠ 0)
    (hz : ‖affineCoords W P false / affineCoords W P true‖ ≤ r)
    (hw : ‖1 / affineCoords W P true‖ ≤ r^3)
    (hu : ‖affineCoords W Q false / affineCoords W Q true‖ ≤ r)
    (hv' : ‖1 / affineCoords W Q true‖ ≤ r^3) :
    let z := fun R => affineCoords W R false / affineCoords W R true
    ((P+Q) = 0 ∨ affineCoords W (P+Q) true ≠ 0 ∧ ‖1 / affineCoords W (P+Q) true‖ ≤ r^3) ∧
      ‖z (P+Q) - z P - z Q‖ ≤ r^2 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v k =>
      intro z
      by_cases hn : x=u ∧ y=W.negY u v
      · obtain ⟨rfl,rfl⟩ := hn
        rw [Point.add_of_Y_eq rfl rfl]
        refine ⟨.inl rfl,?_⟩
        change ‖(0:K)/0 - x/W.negY x v - x/v‖ ≤ r^2
        rw [zero_div,sub_sub,zero_sub,norm_neg]
        exact (longBallNeg W h₁ h₃ hr hr1 x v hv hu hv').2.2
      have same : x = u → y = v := by
        intro e
        rcases (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp e with he | he
        · exact (Point.some.inj he).2
        · rw [Point.neg_some] at he
          exact (hn (Point.some.inj he)).elim
      obtain ⟨ne,b,err⟩ := longBallStep W h₁ h₂ h₃ h₄ h₆ hr hr1 x y u v h k hy hv same hn hz hw hu hv'
      rw [Point.add_some hn]
      exact ⟨.inr ⟨ne,b⟩,err⟩

include h₁ h₂ h₃ h₄ h₆ in
theorem torsion_long_bound [W.IsElliptic] (P : W.Point) (hp : P ≠ 0)
    (N : ℕ) (ht : N • P = 0) (hn : (N:K) ≠ 0) :
    ‖affineCoords W P false‖ ≤ 1 / ‖(N:K)‖^2 := by
  let x := fun R => affineCoords W R false
  let y := fun R => affineCoords W R true
  let z := fun R => x R / y R
  have eq : W.Equation (x P) (y P) := by
    cases P with
    | zero => exact (hp rfl).elim
    | some _ _ h => exact h.1
  have pos := norm_pos_iff.mpr hn
  apply (le_div_iff₀ (pow_pos pos 2)).mpr
  rcases le_or_gt ‖x P‖ 1 with hl | hl
  · exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ pos.le (IsUltrametricDist.norm_natCast_le_one K N))).trans hl
  obtain ⟨hy,hr,hr1,hw,hx⟩ := long_ball_norm W h₁ h₂ h₃ h₄ h₆ _ _ eq hl
  have h0 : z 0 = 0 := by change (0:K)/0 = 0; exact zero_div _
  have bound : ‖(N:K)‖ ≤ ‖z P‖ := by
    refine long_ball_torsion z P (fun Q => Q = 0 ∨ y Q ≠ 0 ∧ ‖1/y Q‖ ≤ ‖z P‖^3)
      h0 hr1 (.inl rfl) ?_ N ht hr
    intro Q good hu
    by_cases hq : Q = 0
    · subst Q
      rw [add_zero,h0,sub_self,sub_zero,norm_zero]
      exact ⟨.inr ⟨hy,hw.le⟩,sq_nonneg _⟩
    obtain ⟨hv,hv'⟩ := good.resolve_left hq
    exact longBallPointStep W h₁ h₂ h₃ h₄ h₆ hr.le hr1 P Q hp hq hy hv le_rfl hw.le hu hv'
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le bound 2) (norm_nonneg _)).trans hx.le

include h₁ h₂ h₃ h₄ h₆ in
theorem torsion_long_integral [W.IsElliptic] (P : W.Point) (hp : P ≠ 0)
    (N : ℕ) (ht : N • P = 0) (hn : ‖(N:K)‖ = 1) :
    ‖affineCoords W P false‖ ≤ 1 := by
  simpa only [hn,one_pow,div_one] using torsion_long_bound W h₁ h₂ h₃ h₄ h₆ P hp N ht
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
#print axioms torsion_long_bound
#print axioms torsion_long_integral
end Q484.Height
