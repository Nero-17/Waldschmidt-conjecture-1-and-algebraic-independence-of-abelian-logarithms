import Q484.HeightFull.ChosenTailPrices
import Q484.HeightFull.ChosenErasedLift
namespace Q484.HeightGrid
open Q484.Local Q484.Mixed Q484.Smooth Q484.Tensor MvPolynomial
open scoped Classical
variable {F Y V W S : Type} [Field F] [NumberField F] [Fintype Y] [DecidableEq Y]

theorem chosenZeroPrice {P : F → Prop} {H : ℝ} (h : jointEnvelope P H) :
    jointEnvelope (fun z => P z ∨ z = 0) H := by
  obtain ⟨u,a,hu,ha,hf,hi,hc⟩ := h
  refine ⟨u,a,hu,ha,?_,?_,hc⟩
  · rintro v z (hz|rfl)
    · exact hf v z hz
    · simpa using (Real.exp_pos (u v)).le
  · rintro v z (hz|rfl)
    · exact hi v z hz
    · simpa using (Real.exp_pos (a v)).le

theorem chosenMaskedPrices (π : W → Equiv.Perm Y) (bad : W → S → Finset Y)
    (poly : S → Matrix Y Y (MvPolynomial V F))
    (T : Matrix Y Y F) (lift : W → S → Matrix Y Y F)
    {archT archLift costT costLift : ℝ}
    (ha : 0 ≤ archT) (hb : 0 ≤ archLift)
    (hTA : ∀ (τ : F →+* ℂ) u i j m,
      ‖τ (((poly u * T.map (C : F →+* MvPolynomial V F)) i j).coeff m)‖ ≤ archT)
    (harch : ∀ v u i j (τ : F →+* ℂ), ‖τ (lift v u i j)‖ ≤ archLift)
    (envT : jointEnvelope (fun z => ∃ u i j m,
      ((poly u * T.map (C : F →+* MvPolynomial V F)) i j).coeff m = z) costT)
    (hj : jointEnvelope (K := F) (fun z => ∃ v u i j, lift v u i j = z) costLift) :
    let repl := fun v u => eraseRows (bad v u) (waveShear (π v) (poly u)) *
      (waveShear (π v) T).map (C : F →+* MvPolynomial V F) + (lift v u).map C
    (∀ v (τ : F →+* ℂ) u i j m, ‖τ ((repl v u i j).coeff m)‖ ≤ archT + archLift) ∧
    jointEnvelope (fun z => ∃ v u i j m, (repl v u i j).coeff m = z)
      (costT + costLift + Real.log 2) := by
  intro repl
  let mat := fun s : W × S => eraseRows (bad s.1 s.2) (waveShear (π s.1) (poly s.2)) *
    (waveShear (π s.1) T).map (C : F →+* MvPolynomial V F)
  have eq (s : W × S) i j : mat s i j = if i ∈ bad s.1 s.2 then 0 else
      (poly s.2 * T.map (C : F →+* MvPolynomial V F)) (π s.1 i) (π s.1 j) := by
    by_cases h : i ∈ bad s.1 s.2
    · simp [mat, Matrix.mul_apply, eraseRows,h]
    rw [if_neg h]
    have he : mat s i j = (waveShear (π s.1) (poly s.2) *
        (waveShear (π s.1) T).map (C : F →+* MvPolynomial V F)) i j := by
      simp [mat, Matrix.mul_apply,eraseRows,h]
    rw [he,waveShear_polynomial]
    rfl
  have hm : jointEnvelope (fun z => ∃ s i j d, (mat s i j).coeff d = z) costT := by
    refine (chosenZeroPrice envT).mono ?_ le_rfl
    rintro z ⟨s,i,j,d,rfl⟩
    rw [eq]
    split
    · right; simp
    · exact Or.inl ⟨s.2,π s.1 i,π s.1 j,d,rfl⟩
  constructor
  · intro v τ u i j m
    change ‖τ (((mat (v,u) + (lift v u).map C : Matrix Y Y (MvPolynomial V F)) i j).coeff m)‖ ≤ _
    rw [Matrix.add_apply,MvPolynomial.coeff_add,map_add,Matrix.map_apply,coeff_C,eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · split
      · simpa using ha
      · exact hTA τ u _ _ m
    · split
      · exact harch v u i j τ
      · simpa using hb
  · have hl : jointEnvelope (K := F) (fun z => ∃ s : W × S, ∃ i j, lift s.1 s.2 i j = z) costLift := by
      refine hj.mono ?_ le_rfl
      rintro z ⟨s,i,j,rfl⟩
      exact ⟨s.1,s.2,i,j,rfl⟩
    refine (family_corrected_envelope mat (fun s => lift s.1 s.2) costT costLift hm hl).mono ?_ le_rfl
    rintro z ⟨v,u,i,j,d,rfl⟩
    exact ⟨(v,u),i,j,d,rfl⟩

#print axioms chosenMaskedPrices
end Q484.HeightGrid

