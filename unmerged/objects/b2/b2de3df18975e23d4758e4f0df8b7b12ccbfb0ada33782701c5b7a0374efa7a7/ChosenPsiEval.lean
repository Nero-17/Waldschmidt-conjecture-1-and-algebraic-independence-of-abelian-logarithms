import Q484.HeightFull.ChosenPsiJet

namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal MvPolynomial
open scoped Classical
noncomputable section
variable {F K A T I J : Type} [Field F] [Field K] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F) (x : A → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J)

theorem chosenPsiCut_apply (c : I → F) (cut : ℕ) (k : Fin d → ℕ)
    (φ : F →+* K) (z : MarkParam I J → K) :
    let ψ := eval₂Hom φ z
    ψ (jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut) =
      chosenJetLinear
        (fun i j => ∑ t, C (shearMatrix row col z t (e i)) * MvPolynomial.map φ (W t j))
        (φ ∘ x) k (MvPolynomial.map ψ (chosenPsiCut terms q index c cut)) := by
  intro ψ
  unfold jetCut MarkSeries.layer markedLayer chosenPsiCut
  simp only [chosenPsiSeries, map_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul, map_smul,
    smul_eq_mul, mul_comm]
  have hm (p : MvPolynomial A F) :
      MvPolynomial.map ψ (MvPolynomial.map (C : F →+* MvPolynomial (MarkParam I J) F) p) =
      MvPolynomial.map φ p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | mul_X p i h' => simp only [map_mul, MvPolynomial.map_X, h']
  rw [hm]
  exact congrArg (fun a => ψ (∏ j, smallCoordinate c (index h t j)) * a)
    (chosenMarkedJet_eval e row col φ z W (q h t) x k)

#print axioms chosenPsiCut_apply
end
end Q484.HeightGrid
