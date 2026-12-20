import Q484.Local.OtherQuotient
import Q484.Projection.GGKEnvelope
import Q484.Projection.GGKScale
import Q484.HeightFull.MarkedProjection
namespace Q484.HeightFull
open Q484.Local Q484.AddChange NumberField
open scoped Classical
set_option maxHeartbeats 2600000

theorem projectiveFamilySum {L X : Type*} [Field L] [NumberField L]
    {family : X → L → Prop} {H : X → ℝ}
    (h : ∀ x, jointEnvelope (family x) (H x)) (T : Finset X) :
    jointEnvelope (fun z => ∃ x ∈ T, family x z) (∑ x ∈ T, H x) := by
  classical
  unfold jointEnvelope at h
  choose f a hf ha hfin hinf hc using h
  refine ⟨fun v => ∑ x ∈ T, f x v, fun v => ∑ x ∈ T, a x v,
    fun v => Finset.sum_nonneg fun x _ => hf x v,
    fun v => Finset.sum_nonneg fun x _ => ha x v, ?_, ?_, ?_⟩
  · rintro v z ⟨x, hx, hz⟩
    exact (hfin x v z hz).trans (Real.exp_le_exp.mpr
      (Finset.single_le_sum (f := fun y => f y v) (fun y _ => hf y v) hx))
  · rintro v z ⟨x, hx, hz⟩
    exact (hinf x v z hz).trans (Real.exp_le_exp.mpr
      (Finset.single_le_sum (f := fun y => a y v) (fun y _ => ha y v) hx))
  intro s
  calc
    _ = ∑ x ∈ T, coefficientCost s (f x) (a x) := by
      simp only [coefficientCost, Finset.sum_div, Finset.mul_sum, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
    _ ≤ ∑ x ∈ T, H x := Finset.sum_le_sum fun x _ => hc x s


variable {F T P : Type} [Field F] [NumberField F]

theorem projectiveRatioFactor [Fintype P] (x : P → F) (i : P) (H : ℝ) (hH : 0 ≤ H)
    (hx : x i ≠ 0 → Height.logHeight x / (Module.finrank ℚ F : ℝ) ≤ H) :
    jointEnvelope (fun z => ∃ j, x j / x i = z) H := by
  by_cases hi : x i = 0
  · refine ⟨fun _ => 0,fun _ => 0,fun _ => le_rfl,fun _ => le_rfl,?_,?_,?_⟩
    · rintro v z ⟨j,rfl⟩
      simp [hi]
    · rintro v z ⟨j,rfl⟩
      simp [hi]
    · intro s
      simpa [coefficientCost] using hH
  letI : Nonempty P := ⟨i⟩
  have he : (fun t : Option P => t.elim (1:F) (fun j => x j / x i)) =
      (x i)⁻¹ • (x ∘ (fun t : Option P => t.elim i id)) := by
    funext t
    cases t with
    | none => exact (inv_mul_cancel₀ hi).symm
    | some j => exact div_eq_inv_mul _ _
  apply (joint_of_affine (fun j => x j / x i)).mono (fun _ h => h)
  refine le_trans ?_ (hx hi)
  unfold affineHeight
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [he, Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hi)]
  exact Height.logHeight_comp_le (fun t : Option P => t.elim i id) x

theorem projectiveRatioRows [Fintype T] [Fintype P] {Y : Type}
    (denom : T → P) (point : Y → T → P → F) (H : T → ℝ) (hH : ∀ t, 0 ≤ H t)
    (hx : ∀ y t, point y t (denom t) ≠ 0 →
      Height.logHeight (point y t) / (Module.finrank ℚ F : ℝ) ≤ H t) :
    ∀ y, jointEnvelope (K:=F) (fun z => ∃ j : T × P,
      point y j.1 j.2 / point y j.1 (denom j.1) = z) (∑ t, H t) := by
  intro y
  refine (projectiveFamilySum (family:=fun t z => ∃ j, point y t j / point y t (denom t) = z)
    (H:=H) (fun t => projectiveRatioFactor (point y t) (denom t) (H t) (hH t) (hx y t))
    Finset.univ).mono ?_ le_rfl
  rintro z ⟨⟨t,j⟩,hz⟩
  exact ⟨t,Finset.mem_univ _,j,hz⟩

#print axioms projectiveRatioRows
end Q484.HeightFull

