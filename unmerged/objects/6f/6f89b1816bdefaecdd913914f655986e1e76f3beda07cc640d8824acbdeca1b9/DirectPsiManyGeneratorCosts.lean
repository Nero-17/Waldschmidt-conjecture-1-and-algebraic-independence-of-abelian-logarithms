import Q484.SignedFull.DirectPsiChart
import Q484.HeightFull.ChosenGeneratorCosts

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Local Q484.Height Q484.Smooth Q484.HeightGrid MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 2400000
variable {I J F K : Type} [Field F] [Field K] [DecidableEq (Col I J)]

def chosenAxisOfGen : ChosenGenerator I J → PsiAxis I
  | .inr (.inl (t,_)) => t
  | _ => .inr (.inl 0)

noncomputable def chosenManyGeneratorField (n : K) (g₂ : PsiAxis I → K) (s : Col I J)
    (j : ChosenGenerator I J) : MvPolynomial (ChosenGenerator I J) K :=
  chosenGeneratorField n (g₂ (chosenAxisOfGen j)) s j

theorem chosenManyGeneratorDegree (n : F) (g₂ : PsiAxis I → F) (i : Col I J)
    (j : ChosenGenerator I J) : (chosenManyGeneratorField n g₂ i j).totalDegree ≤ 2 :=
  chosenGeneratorDegree n (g₂ (chosenAxisOfGen j)) i j

theorem chosenManyGeneratorField_map (φ : K →+* F) (n : K) (g₂ : PsiAxis I → K)
    (i : Col I J) (j : ChosenGenerator I J) :
    MvPolynomial.map φ (chosenManyGeneratorField n g₂ i j) =
      chosenManyGeneratorField (φ n) (fun t => φ (g₂ t)) i j :=
  chosenGeneratorField_map φ n (g₂ (chosenAxisOfGen j)) i j

theorem chosenManyGeneratorCosts [NumberField K] [Fintype I] [Fintype J]
    {d : ℕ} (e : Fin d ≃ Col I J) (p : ℕ) [Fact p.Prime] (n : K) (g₂ : PsiAxis I → K) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let W := chosenManyGeneratorField (I:=I) (J:=J) (algebraMap K F n) (fun t => algebraMap K F (g₂ t))
      (∀ i j, (W i j).totalDegree ≤ 2) ∧
      (∃ U : Ideal (𝓞 F), U ≠ ⊥ ∧ normalizedLogNorm U ≤ G ∧
        ∀ i j m, IdealClears U ((W i j).coeff m)) ∧
      (∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G) ∧
      ∀ {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p] Cp]
        (ι : F →+* Cp) i j m, ‖ι ((W i j).coeff m)‖ ≤ Real.exp G := by
  obtain ⟨_,G,hG,h⟩ := fixedW_receive p (fun i => chosenManyGeneratorField n g₂ (e i))
  refine ⟨G,hG,?_⟩
  intro F _ _ _ W
  obtain ⟨_,hw,ha,hr⟩ := h F
  simp only [chosenManyGeneratorField_map] at hw ha hr
  obtain ⟨U,hU,nU,cU⟩ := jointEnvelope.ideal hw
  refine ⟨chosenManyGeneratorDegree _ _,⟨U,hU,nU,?_⟩,?_,?_⟩
  · intro i j m
    exact cU _ ⟨e.symm i,j,m,by rw [e.apply_symm_apply]⟩
  · intro ψ i j m
    simpa only [e.apply_symm_apply] using ha ψ (e.symm i) j m
  · intro Cp _ _ _ ι i j m
    simpa only [e.apply_symm_apply] using hr (fun _ : Unit => ι) () (e.symm i) j m

#print axioms chosenManyGeneratorCosts
end Q484.Signed.Direct
