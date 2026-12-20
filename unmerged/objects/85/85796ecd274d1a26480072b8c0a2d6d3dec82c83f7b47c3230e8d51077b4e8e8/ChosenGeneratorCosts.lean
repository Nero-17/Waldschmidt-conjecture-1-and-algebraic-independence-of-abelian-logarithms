import Q484.HeightFull.ChosenGeneratorField
import Q484.HeightFull.FixedWReceive
import Q484.Local.EnvelopeIdeal

namespace Q484.HeightGrid
open Q484.Crystal Q484.Local Q484.Height Q484.Smooth MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 2400000
variable {I J F K : Type} [Field F] [Field K] [DecidableEq (Col I J)]

theorem chosenGeneratorDegree (n g₂ : F) (i : Col I J) (j : ChosenGenerator I J) :
    (chosenGeneratorField n g₂ i j).totalDegree ≤ 2 := by
  have hd (p : Prop) [Decidable p] (a : F) :
      (if p then C a else (0 : MvPolynomial (ChosenGenerator I J) F)).totalDegree ≤ 0 := by
    split <;> simp
  rcases j with _ | (⟨t,r⟩|⟨j,b⟩)
  · simp only [chosenGeneratorField]
    split <;> simp
  · fin_cases r
    · simp only [chosenGeneratorField, Matrix.cons_val_zero]
      refine (totalDegree_add _ _).trans (max_le ((hd _ _).trans (by decide)) ?_)
      exact (totalDegree_mul _ _).trans ((Nat.add_le_add le_rfl (hd _ _)).trans (by simp))
    · simp only [chosenGeneratorField, Matrix.cons_val_one]
      exact (totalDegree_mul _ _).trans ((Nat.add_le_add le_rfl (hd _ _)).trans (by simp))
    · change ((C 6 * X (.inr (.inl (t,1)) : ChosenGenerator I J)^2 - C (g₂/2)) *
        (if i = chosenAxis t 0 then C (chosenFactor n t) else (0 : MvPolynomial (ChosenGenerator I J) F))).totalDegree ≤ 2
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add (show _ ≤ 2 from ?_) (hd _ _)).trans (by decide))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
      · rw [totalDegree_C,zero_add]
        exact (totalDegree_pow _ _).trans (by simp)
      · simp
  · simp only [chosenGeneratorField]
    split
    · exact (totalDegree_mul _ _).trans (by simp)
    · simp

theorem chosenGeneratorField_map (φ : K →+* F) (n g₂ : K) (i : Col I J) (j : ChosenGenerator I J) :
    MvPolynomial.map φ (chosenGeneratorField n g₂ i j) = chosenGeneratorField (φ n) (φ g₂) i j := by
  have hf (t : I ⊕ (Fin 2 ⊕ Fin 2)) : φ (chosenFactor n t) = chosenFactor (φ n) t := by
    cases t <;> simp [chosenFactor]
  have hi (p : Prop) [Decidable p] (a : MvPolynomial (ChosenGenerator I J) K) :
      MvPolynomial.map φ (if p then a else 0) = if p then MvPolynomial.map φ a else 0 := by
    split <;> simp
  rcases j with _ | (⟨t,r⟩|⟨j,b⟩)
  · simp [chosenGeneratorField,hi]
  · fin_cases r <;> simp [chosenGeneratorField,hi,hf,map_ofNat]
  · cases b <;> simp [chosenGeneratorField,hi]

theorem chosenGeneratorCosts [NumberField K] [Fintype I] [Fintype J]
    {d : ℕ} (e : Fin d ≃ Col I J) (p : ℕ) [Fact p.Prime] (n g₂ : K) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let W := chosenGeneratorField (I:=I) (J:=J) (algebraMap K F n) (algebraMap K F g₂)
      (∀ i j, (W i j).totalDegree ≤ 2) ∧
      (∃ U : Ideal (𝓞 F), U ≠ ⊥ ∧ normalizedLogNorm U ≤ G ∧
        ∀ i j m, IdealClears U ((W i j).coeff m)) ∧
      (∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G) ∧
      ∀ {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p] Cp]
        (ι : F →+* Cp) i j m, ‖ι ((W i j).coeff m)‖ ≤ Real.exp G := by
  obtain ⟨_,G,hG,h⟩ := fixedW_receive p (fun i => chosenGeneratorField n g₂ (e i))
  refine ⟨G,hG,?_⟩
  intro F _ _ _ W
  obtain ⟨_,hw,ha,hr⟩ := h F
  simp only [chosenGeneratorField_map] at hw ha hr
  obtain ⟨U,hU,nU,cU⟩ := jointEnvelope.ideal hw
  refine ⟨chosenGeneratorDegree _ _,⟨U,hU,nU,?_⟩,?_,?_⟩
  · intro i j m
    exact cU _ ⟨e.symm i,j,m,by rw [e.apply_symm_apply]⟩
  · intro ψ i j m
    simpa only [e.apply_symm_apply] using ha ψ (e.symm i) j m
  · intro Cp _ _ _ ι i j m
    simpa only [e.apply_symm_apply] using hr (fun _ : Unit => ι) () (e.symm i) j m

#print axioms chosenGeneratorCosts
end Q484.HeightGrid
