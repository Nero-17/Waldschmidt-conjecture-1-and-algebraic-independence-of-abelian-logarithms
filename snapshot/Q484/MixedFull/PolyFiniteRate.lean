import Q484.Local.JointFiniteExact
import Q484.PositiveSection.ZeroSpecializeFin
import Q484.MixedFull.MixedGridPolynomial

namespace Q484.Mixed
open NumberField Q484.Local Q484.Division Q484.PositiveSection Q484.ReceivingFull MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F K I S V : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] {d J : ℕ}

theorem polyFiniteRate (P : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (bad : FinitePlace F → Finset I) (H B : ℝ) (hB : 0 ≤ B)
    (he : jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (P u y k).coeff m = z) H)
    (hr : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ J →
      ∀ m, ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        ((P u i k).coeff m)‖ ≤ (2 : ℝ)^B) :
    ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ s, coefficientCost s b (fun _ => 0) ≤ H / Real.log 2 + B) ∧
      (∀ v : ↥(IsDedekindDomain.primesOverFinset place (𝓞 F)),
        b (FinitePlace.mk (vPrime (NeZero.ne place) v)) =
          receivingCost p B (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
      ∀ v u i, i ∉ bad v → ∀ k, (∑ j, k j) ≤ J → ∀ m, v ((P u i k).coeff m) ≤ (2 : ℝ)^b v := by
  obtain ⟨f,a,hf,ha,cf,_,cc⟩ := he
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let g := fun v => f v / Real.log 2
  have hc (s : Finset (FinitePlace F)) : coefficientCost s g (fun _ => 0) ≤ H / Real.log 2 := by
    have hs : (∑ v ∈ s, f v / (Module.finrank ℚ F : ℝ)) ≤ H :=
      le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun w _ =>
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ha w))) (cc s)
    simpa only [coefficientCost,g,mul_zero,Finset.sum_const_zero,add_zero,Finset.sum_div,
      div_right_comm _ (Real.log 2) (Module.finrank ℚ F : ℝ)] using
      div_le_div_of_nonneg_right hs hl.le
  let accept := fun (w : ↥(receivingPlaces F place)) (i : I) => i ∉ bad w.val
  let other := fun (v : FinitePlace F) (i : I) => i ∉ bad v
  obtain ⟨hb,hc',he'⟩ := jointFiniteExact place p accept other g (fun _ => 0) B
    (H / Real.log 2) (fun v => div_nonneg (hf v) hl.le) hB hc
    (fun i z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m, (P u i k).coeff m = z)
    (by rintro w i hi _ ⟨u,k,hk,m,rfl⟩; exact hr w u i hi k hk m)
    (by
      rintro v _ i _ _ ⟨u,k,hk,m,rfl⟩
      unfold g
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel₀ _ hl.ne']
      exact cf v _ ⟨u,i,k,hk,m,rfl⟩)
  refine ⟨_,hb,hc',jointRate_receive place p B g,?_⟩
  intro v u i hi k hk m
  refine he' v i ?_ _ ⟨u,k,hk,m,rfl⟩
  by_cases hv : v ∈ receivingPlaces F place
  · exact (jointGood_accept place accept other ⟨v,hv⟩ i).mpr hi
  · rw [jointGood_other place accept other v hv]
    exact hi

theorem mixedDiscJet_finite {dim n l : ℕ} {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim)) (x : F) (A J : ℕ)
    (q : (Fin l → ℕ) → F) (j : Fin l → ℕ) (v : FinitePlace F) (B : ℝ) (hb : 0 ≤ B)
    (hp : ∀ m, v ((discJet h x A J q j).coeff m) ≤ B) (m : (Fin n ⊕ T) →₀ ℕ) :
    v ((mixedDiscJet e h x A J q j).coeff m) ≤ B := by
  unfold mixedDiscJet
  by_cases hz : (rename e (zeroSpecialize (discJet h x A J q j))).coeff m = 0
  · rw [hz,map_zero]; exact hb
  obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero e _ m hz
  rw [coeff_rename_mapDomain e e.injective]
  exact zeroSpecializeFin v _ hb hp a

end Q484.Mixed
