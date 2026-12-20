import Q484.HeightFull.ReceiveChartGrowth
import Q484.MixedFull.RestoreBox

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion MvPolynomial
noncomputable section
variable {I J V X F : Type} [Field F] [Fintype X] [DecidableEq X]
    (row col : J → I) (scale : ℕ) (u : V → Option (MarkIndex I J))
    {L : ℕ} (x : MarkParam I J → Fin L)

def signedSite : V → ℤ :=
  chartArgument row col scale (fun i => ((x i).val : ℤ)) ∘ u

theorem signedSite_size (a : V) :
    (signedSite row col scale u x a).natAbs ≤ scale * (L + L*L + L*L) := by
  have hx (i : MarkParam I J) : ‖(Int.castRingHom ℂ) ((x i).val : ℤ)‖ ≤ (L : ℝ) := by
    simp only [map_natCast,Complex.norm_natCast]
    exact_mod_cast (x i).isLt.le
  have h := chartArgument_bound row col scale
    (Int.castRingHom ℂ ∘ fun i => ((x i).val : ℤ)) hx (u a) (by positivity)
  rw [← chartArgument_map] at h
  change ‖((signedSite row col scale u x a : ℤ) : ℂ)‖ ≤ _ at h
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem signedSite_eval (D : MvPolynomial V F) :
    eval (fun i => gridNode F (x i)) (chartSubstitution row col scale u D) =
      eval (fun a => (signedSite row col scale u x a : F)) D := by
  have h : (fun a => (signedSite row col scale u x a : F)) =
      chartArgument row col scale (fun i => gridNode F (x i)) ∘ u := by
    funext a
    change (Int.castRingHom F) (chartArgument row col scale
      (fun i => ((x i).val : ℤ)) (u a)) = _
    rw [chartArgument_map]
    simp [gridNode,Function.comp_def]
  rw [h]
  simpa using chartSubstitution_eval (RingHom.id F) row col scale u D
    (fun i => gridNode F (x i))

def signedLeft (σ : F →+* ℂ) (raw : Matrix X X (MvPolynomial V F)) :=
  (raw.map (eval (fun a => (signedSite row col scale u x a : F)))).map σ

theorem signedSite_shift (σ : F →+* ℂ) (raw : Matrix X X (MvPolynomial V F))
    (corr lift : Matrix X X F) (err : Matrix X X ℂ)
    {δ : ℝ} (he : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ δ) (i j : X) :
    let D := raw * corr.map (C : F →+* MvPolynomial V F) + lift.map (C : F →+* MvPolynomial V F)
    let model := (signedLeft row col scale u x σ raw - err) * corr.map σ + lift.map σ
    ‖σ (eval (fun k => gridNode F (x k)) (chartSubstitution row col scale u (D i j))) -
      model i j‖ ≤ δ * ∑ k, ‖σ (corr k j)‖ := by
  intro D model
  rw [signedSite_eval]
  have eq : σ (eval (fun a => (signedSite row col scale u x a : F)) (D i j)) =
      (signedLeft row col scale u x σ raw * corr.map σ + lift.map σ) i j := by
    simp only [D,signedLeft,Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,
      map_add,map_sum,map_mul,eval_C]
  rw [eq]
  unfold model
  rw [sub_mul,Matrix.add_apply,Matrix.add_apply,Matrix.sub_apply,add_sub_add_right_eq_sub,
    sub_sub_cancel,Matrix.mul_apply,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((Q484.Mixed.operator_entry err i k).trans he) (norm_nonneg _)

end
end Q484.HeightGrid
