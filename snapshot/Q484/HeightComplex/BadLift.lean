import Q484.HeightComplex.BadOpen
import Q484.HeightComplex.BadPoint

namespace Q484.Height
open Q484.Smooth Q484.Scales MarkedProjection
open scoped Classical
variable {d N J : ℕ} [NeZero N] {I : Type} [Fintype I] {J₀ : I → Type}

abbrev HpLift (S : I → Finset ℂ) (T : Finset (ℤ × ℤ)) := (Σ i, ↥(S i)) × ↥T

set_option maxHeartbeats 2200000 in
theorem hp_lift_rows (A : FrameForms J₀ d) (periods : FW.Periods)
    (S : I → Finset ℂ) (T : Finset (ℤ × ℤ)) {B R ε r : ℝ}
    (hr : 1 ≤ R) (he : ε = (R^50)⁻¹) (mesh : (N : ℝ)⁻¹ ≤ ε)
    (hsmall : r*R ≤ ε) (hb : 0 ≤ B)
    (size : 18*(d : ℝ) + Fintype.card (HpLift S T)*(16*B+1)^2 ≤ R^10)
    (op : ∀ i x, ‖A.z i x‖ ≤ R*‖x‖)
    (outside : ∀ x : Fin d → ℂ, ‖x‖ ≤ 2 → ∀ i, ∀ u ∈ S i, ∀ t ∉ T,
      4 ≤ ‖A.z i x - u - FW.period periods t‖)
    (count : ∀ i, ∀ u ∈ S i, ∀ t ∈ T, ∃ tube : Finset (HpGrid d N),
      (tube.card : ℝ) ≤ (16*B*ε + (N : ℝ)⁻¹)^2 * Fintype.card (HpGrid d N) ∧
      ∀ x, dist (A.z i (hpComplexCenter x)) (u + FW.period periods t) ≤ 8*ε → x ∈ tube) :
    ∃ bad : Finset (HpGrid d N),
      Fintype.card (JetIndex d J) * bad.card ≤ hpDeleted d N J R ∧
      bad.card * ⌊R⌋₊^40 ≤ Fintype.card (HpGrid d N) ∧
      (∀ x ∉ bad, ∀ i, 8*ε ≤ hpRealCenter x i ∧ hpRealCenter x i ≤ 1-8*ε) ∧
      ∀ z : Fin d → ℂ, ‖z‖ ≤ 2 → ∀ x ∉ bad, dist z (hpComplexCenter x) ≤ 4*r →
        ∀ i, FW.away periods (S i) (4*ε) (A.z i z) := by
  have hR : 0 < R := by linarith
  have he1 : ε ≤ 1 := by rw [he]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  let pole (a : HpLift S T) := a.1.2.val + FW.period periods a.2.val
  let zed (_ : Unit) (a : HpLift S T) (x : HpGrid d N) (y : Fin d → ℂ) :=
    A.z a.1.1 (hpComplexCenter x + y)
  choose tube htube hmem using fun a : HpLift S T =>
    count a.1.1 a.1.2.val a.1.2.property a.2.val a.2.property
  have sep (v : Unit) (a : HpLift S T) (x : HpGrid d N) (hx : x ∉ tube a) :
      8*ε ≤ dist (zed v a x 0) (pole a) := by
    dsimp only [zed,pole]
    rw [add_zero]
    exact (lt_of_not_ge fun h => hx (hmem a x h)).le
  have lip (v : Unit) (a : HpLift S T) (x : HpGrid d N) (y : Fin d → ℂ) :
      dist (zed v a x 0) (zed v a x y) ≤ R * dist y 0 := by
    simpa [zed,map_add,dist_eq_norm] using op a.1.1 y
  obtain ⟨_,_,bad,hbad⟩ := hp_point_bad_rows (J := J) (c := 0) (C := 5)
    (0 : Fin d → ℂ) zed (fun _ => pole) (fun _ => tube) hr (by decide : 50 ≤ 50)
    he mesh hb size (by norm_num; linarith) (by positivity : 0 < 4/R) hR.le
    (by field_simp <;> norm_num) (fun _ => htube) sep (fun v a x _ y _ => lip v a x y)
  obtain ⟨h₁,h₂,good⟩ := hbad ()
  refine ⟨bad (),h₁,h₂,fun x hx => (good x hx).1,?_⟩
  intro z hz x hx hclose i u hu t
  by_cases ht : t ∈ T
  · let a : HpLift S T := (⟨i,⟨u,hu⟩⟩,⟨t,ht⟩)
    have hy : z - hpComplexCenter x ∈ Metric.closedBall (0 : Fin d → ℂ) (4/R*ε) := by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      refine hclose.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      linarith
    have h := (good x hx).2 a _ hy
    simpa only [zed,pole,a,add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,dist_eq_norm,← sub_sub] using h
  · exact le_trans (by linarith : 4*ε ≤ 4) (outside z hz i u hu t ht)

end Q484.Height
