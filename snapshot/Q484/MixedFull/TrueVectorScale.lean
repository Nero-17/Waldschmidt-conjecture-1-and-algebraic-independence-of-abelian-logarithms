import Q484.MixedFull.TrueVectorHeight
import Q484.ReceivingFull.GridAux

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.Scales
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem trueVectorScale {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    ∀ᶠ i in atTop, H * (1 + Real.log ((m i ^ k : ℕ) : ℝ)) + Real.log ((m i ^ k : ℕ) : ℝ) ≤
      smoothR (m i)^2 := by
  have top := smooth_top.comp h.m_top
  filter_upwards [top.eventually (eventually_ge_atTop 1),
    top.eventually (eventually_ge_atTop (H+(H+1)*k)), h.m_top.eventually (eventually_ge_atTop 2),
    (h.U_R 1 1 zero_lt_one).def zero_lt_one] with i hr hk hm hu
  let R := smoothR (m i)
  change 1 ≤ R at hr
  change H+(H+1)*k ≤ R at hk
  have hr₀ := zero_lt_one.trans_le hr
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2m : (2:ℝ) ≤ m i := by exact_mod_cast hm
  have hx : 1 ≤ Q484.Scales.X (m i) := by
    unfold Q484.Scales.X Real.logb
    rw [le_div_iff₀ h2, one_mul]
    exact Real.log_le_log (by norm_num) h2m
  have hl : Real.log (m i:ℝ) ≤ Q484.Scales.X (m i) := by
    have he : Real.log (m i:ℝ) = Q484.Scales.X (m i) * Real.log 2 :=
      (div_mul_cancel₀ _ h2.ne').symm
    rw [he]
    exact mul_le_of_le_one_right (by linarith)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have hl' : Real.log (m i:ℝ) ≤ (auxU 1 (m i):ℝ) := by
    refine hl.trans (le_trans ?_ (Nat.le_ceil ((Q484.Scales.X (m i))^(10*1))))
    simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ 10*1)
  change ‖(auxU 1 (m i):ℝ)^(1:ℝ)‖ ≤ 1 * ‖R^(1:ℝ)‖ at hu
  rw [one_mul, Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hr₀] at hu
  rw [Nat.cast_pow, Real.log_pow]
  calc
    _ = H + (H+1)*k * Real.log (m i:ℝ) := by ring
    _ ≤ H * R + (H+1)*k * R :=
      add_le_add (le_mul_of_one_le_right hH hr)
        (mul_le_mul_of_nonneg_left (hl'.trans hu) (by positivity))
    _ ≤ R^2 := by rw [← add_mul,sq]; exact mul_le_mul_of_nonneg_right hk hr₀.le

theorem trueVectorHeightScale {K I ρ : Type} [Field K] [NumberField K] [Fintype I] [Fintype ρ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) = C.U)
    (R : E.points) (hsil : SilvermanHeight (K := K) A) (dim : ℕ)
    {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) :
    ∀ᶠ j in atTop, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
        {n : ℕ} [NeZero (m j ^ k)] {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
        (label : (Fin n ⊕ T → ZMod (m j ^ k)) →+ vectorPoints E T F)
        (Q : vectorPoints E T F), (m j ^ k) • Q.1 = restrictPoints E.total (fieldPointArrow K F) R →
        ∀ y, jointEnvelope (K := F) (fun z => ∃ a, trueVectorTuple e C label Q y a = z)
          (smoothR (m j)^2) := by
  obtain ⟨H,hH,hx⟩ := trueVectorHeight E f hf i C hU R hsil dim
  filter_upwards [trueVectorScale h k H hH] with j hj
  intro F _ _ _ n _ T e label Q hQ y
  exact (hx F e label Q hQ y).mono (fun _ h => h) hj

#print axioms trueVectorHeightScale
end Q484.Mixed
