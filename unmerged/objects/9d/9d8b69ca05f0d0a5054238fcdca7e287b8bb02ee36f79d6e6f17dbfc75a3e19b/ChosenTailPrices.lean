import Q484.SignedFull.ActualTailTrimArch

namespace Q484.HeightGrid
open Q484.Local Q484.Mixed Q484.Smooth Q484.Tensor MvPolynomial
open scoped Classical
variable {F Y V W S : Type} [Field F] [NumberField F] [Fintype Y] [DecidableEq Y]

theorem chosenTailUnion {P Q : F → Prop} {H G : ℝ}
    (h : jointEnvelope P H) (k : jointEnvelope Q G) :
    jointEnvelope (fun z => P z ∨ Q z) (H+G) := by
  obtain ⟨u,a,hu,ha,hf,hi,hc⟩ := h
  obtain ⟨w,b,hw,hb,kf,ki,kc⟩ := k
  refine ⟨fun v => u v+w v, fun v => a v+b v, fun v => add_nonneg (hu v) (hw v),
    fun v => add_nonneg (ha v) (hb v), ?_, ?_, ?_⟩
  · rintro v z (hz|hz)
    · exact (hf v z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hw v)))
    · exact (kf v z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hu v)))
  · rintro v z (hz|hz)
    · exact (hi v z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hb v)))
    · exact (ki v z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (ha v)))
  intro s
  rw [coefficientCost_add]
  exact add_le_add (hc s) (kc s)

theorem chosenTailPrices (π : W → Equiv.Perm Y)
    (poly : S → Matrix Y Y (MvPolynomial V F)) (raw : S → Matrix Y Y F)
    (T U : Matrix Y Y F) (lift : W → S → Matrix Y Y F)
    {archT archU archLift costT costU costLift : ℝ}
    (hb : 0 ≤ archLift)
    (hLA : ∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU)
    (hTA : ∀ (τ : F →+* ℂ) u i j m,
      ‖τ (((poly u * T.map (C : F →+* MvPolynomial V F)) i j).coeff m)‖ ≤ archT)
    (harch : ∀ v u i j (τ : F →+* ℂ), ‖τ (lift v u i j)‖ ≤ archLift)
    (envT : jointEnvelope (fun z => ∃ u i j m,
      ((poly u * T.map (C : F →+* MvPolynomial V F)) i j).coeff m = z) costT)
    (envU : jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU)
    (hj : jointEnvelope (K := F) (fun z => ∃ v u i j, lift v u i j = z) costLift) :
    let repl := fun v u => waveShear (π v) (poly u) *
      (waveShear (π v) T).map (C : F →+* MvPolynomial V F) + (lift v u).map C
    let family := fun z => ∃ v u i j m, (repl v u i j).coeff m = z
    (∀ v (τ : F →+* ℂ) u i j m, ‖τ ((repl v u i j).coeff m)‖ ≤ archT + archLift) ∧
    jointEnvelope family (costT + costLift + Real.log 2) ∧
    (∀ (τ : F →+* ℂ) z, ((∃ u i j, (raw u * U) i j = z) ∨ family z) →
      ‖τ z‖ ≤ max archU (archT + archLift)) ∧
    jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) := by
  intro repl family
  have h (v : W) (τ : F →+* ℂ) u i j m : ‖τ ((repl v u i j).coeff m)‖ ≤ archT + archLift :=
    liftSample_arch (π v) (poly u) T (lift v u) τ archT archLift hb (hTA τ u)
      (fun i j => harch v u i j τ) i j m
  have he := trim_replacement_envelope π poly T lift envT hj
  refine ⟨h,he,?_,chosenTailUnion envU he⟩
  rintro τ z (⟨u,i,j,rfl⟩|⟨v,u,i,j,m,rfl⟩)
  · exact (hLA τ u i j).trans (le_max_left _ _)
  · exact (h v τ u i j m).trans (le_max_right _ _)

#print axioms chosenTailPrices
end Q484.HeightGrid
