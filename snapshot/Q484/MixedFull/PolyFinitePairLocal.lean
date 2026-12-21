import Q484.MixedFull.PolyFiniteRate

namespace Q484.Mixed
open NumberField Q484.Local Q484.Division Q484.PositiveSection Q484.ReceivingFull MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F K I S V : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] {d J : ℕ}

theorem polyFiniteRateLocal (P : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (bad : FinitePlace F → Finset I) (H B : ℝ) (hB : 0 ≤ B)
    (he : ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ s, coefficientCost s f (fun _ => 0) ≤ H) ∧
      ∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k, (∑ j, k j) ≤ J → ∀ m,
        v ((P u i k).coeff m) ≤ Real.exp (f v))
    (hr : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ J →
      ∀ m, ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        ((P u i k).coeff m)‖ ≤ (2 : ℝ)^B) :
    ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ s, coefficientCost s b (fun _ => 0) ≤ H / Real.log 2 + B) ∧
      (∀ v : ↥(IsDedekindDomain.primesOverFinset place (𝓞 F)),
        b (FinitePlace.mk (vPrime (NeZero.ne place) v)) =
          receivingCost p B (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
      ∀ v u i, i ∉ bad v → ∀ k, (∑ j, k j) ≤ J → ∀ m, v ((P u i k).coeff m) ≤ (2 : ℝ)^b v := by
  obtain ⟨f,hf,cc,cf⟩ := he
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let g := fun v => f v / Real.log 2
  have hc (s : Finset (FinitePlace F)) : coefficientCost s g (fun _ => 0) ≤ H / Real.log 2 := by
    have hs : (∑ v ∈ s, f v / (Module.finrank ℚ F : ℝ)) ≤ H :=
      by simpa only [coefficientCost,mul_zero,Finset.sum_const_zero,add_zero] using cc s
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
      rintro v _ i hi _ ⟨u,k,hk,m,rfl⟩
      unfold g
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel₀ _ hl.ne']
      exact cf v u i hi k hk m)
  refine ⟨_,hb,hc',jointRate_receive place p B g,?_⟩
  intro v u i hi k hk m
  refine he' v i ?_ _ ⟨u,k,hk,m,rfl⟩
  by_cases hv : v ∈ receivingPlaces F place
  · exact (jointGood_accept place accept other ⟨v,hv⟩ i).mpr hi
  · rw [jointGood_other place accept other v hv]
    exact hi

theorem polyFinitePairLocal (P Q : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (bad : FinitePlace F → Finset I) (H B L D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (he : ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ s, coefficientCost s f (fun _ => 0) ≤ H) ∧
      ∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k, (∑ j, k j) ≤ J → ∀ m,
        v ((P u i k).coeff m) ≤ Real.exp (f v))
    (hr : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ J →
      ∀ m, ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        ((P u i k).coeff m)‖ ≤ (2 : ℝ)^B)
    (he' : jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (Q u y k).coeff m = z) L)
    (hr' : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ J →
      ∀ m, ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        ((Q u i k).coeff m)‖ ≤ (2 : ℝ)^D)
    (aa : InfinitePlace F → ℝ) :
    ∃ b f g : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ s, coefficientCost s b aa ≤ H / Real.log 2 + B + (L / Real.log 2 + D) +
        coefficientCost ∅ (fun _ => 0) aa) ∧
      (∀ v : ↥(IsDedekindDomain.primesOverFinset place (𝓞 F)),
        b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
          receivingCost p (B + D) (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
      (∀ v, f v * g v ≤ (2 : ℝ)^b v) ∧
      (∀ v u i, i ∉ bad v → ∀ k, (∑ j, k j) ≤ J → ∀ m, v ((P u i k).coeff m) ≤ f v) ∧
      (∀ v u i, i ∉ bad v → ∀ k, (∑ j, k j) ≤ J → ∀ m, v ((Q u i k).coeff m) ≤ g v) := by
  obtain ⟨b,hb,hc,hrb,hp⟩ := polyFiniteRateLocal p place P bad H B hB he hr
  obtain ⟨c,hd,hdc,hrc,hq⟩ := polyFiniteRate p place Q bad L D hD he' hr'
  refine ⟨fun v => b v + c v,fun v => (2 : ℝ)^b v,fun v => (2 : ℝ)^c v,
    fun v => add_nonneg (hb v) (hd v),?_,?_,?_,hp,hq⟩
  · intro s
    have hcc := add_le_add (hc s) (hdc s)
    rw [← coefficientCost_add] at hcc
    simpa only [coefficientCost,zero_add,mul_zero,Finset.sum_const_zero,add_zero,Finset.sum_empty]
      using add_le_add hcc (le_refl (coefficientCost ∅ (fun _ => 0) aa))
  · intro v
    simp only [hrb v,hrc v,receivingCost,mul_add,le_refl]
  · intro v
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

#print axioms polyFinitePairLocal
end Q484.Mixed
