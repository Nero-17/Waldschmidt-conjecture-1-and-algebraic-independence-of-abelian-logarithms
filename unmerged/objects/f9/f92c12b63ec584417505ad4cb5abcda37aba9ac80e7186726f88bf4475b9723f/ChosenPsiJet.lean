import Q484.HeightFull.ChosenSymbolicJet
import Q484.HeightGrid.JetSeries

namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {F K A T I J : Type} [Field F] [Field K] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]

private def chosenJetLinear (W : Fin d → A → MvPolynomial A K)
    (x : A → K) (k : Fin d → ℕ) : MvPolynomial A K →ₗ[K] K where
  toFun q := eval x (mixedJetPoly W (fun _ : Unit => q) () k)
  map_add' := by
    have hw {n : ℕ} (a : Fin n → Fin d) (p q : MvPolynomial A K) :
        wordDeriv (fun i r => ∑ j, W i j * pderiv j r) a (p + q) =
          wordDeriv (fun i r => ∑ j, W i j * pderiv j r) a p +
          wordDeriv (fun i r => ∑ j, W i j * pderiv j r) a q := by
      induction n generalizing p q with
      | zero => rfl
      | succ n ih =>
        simp only [wordDeriv, map_add, mul_add, Finset.sum_add_distrib]
        exact ih _ _ _
    intro p q
    unfold mixedJetPoly zeroWordSum wordCoefficient
    simp only [map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp [hw, mul_add]
  map_smul' := by
    have hw {n : ℕ} (a : Fin n → Fin d) (p : MvPolynomial A K) (s : K) :
        wordDeriv (fun i r => ∑ j, W i j * pderiv j r) a (s • p) =
          s • wordDeriv (fun i r => ∑ j, W i j * pderiv j r) a p := by
      induction n generalizing p with
      | zero => rfl
      | succ n ih =>
        rw [wordDeriv, wordDeriv, ← ih]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_smul_comm]
        congr 1
        exact (pderiv j).toLinearMap.map_smul s p
    intro s p
    unfold mixedJetPoly zeroWordSum wordCoefficient
    simp only [RingHom.id_apply, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split
    · rw [hw, mul_smul_comm, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, smul_eq_mul]
    · simp

variable (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F) (x : A → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J)

def chosenPsiSeries (k : Fin d → ℕ) : MarkSeries I J F T where
  terms := terms
  jet h t := chosenMarkedJet e row col W (q h t) x k
  index := index

def chosenPsiCut (c : I → F) (cut : ℕ) : MvPolynomial A (MvPolynomial (MarkParam I J) F) :=
  ∑ h ∈ Finset.range (cut + 1), ∑ t ∈ terms h,
    C (∏ j, smallCoordinate c (index h t j)) * MvPolynomial.map C (q h t)

theorem chosenPsiJet_eval (c : I → F) (cut : ℕ) (k : Fin d → ℕ)
    (φ : F →+* K) (z : MarkParam I J → K) :
    let ψ := eval₂Hom φ z
    ψ (jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut) =
      ψ (chosenSymbolicJet (chosenMarkedField e row col W)
        (chosenPsiCut terms q index c cut) (C ∘ x) k) := by
  intro ψ
  let L := chosenJetLinear (fun i j => MvPolynomial.map ψ (chosenMarkedField e row col W i j))
    (ψ ∘ (C ∘ x)) k
  have h (p : MvPolynomial A (MvPolynomial (MarkParam I J) F)) :
      ψ (chosenSymbolicJet (chosenMarkedField e row col W) p (C ∘ x) k) =
      L (MvPolynomial.map ψ p) := chosenSymbolicJet_eval φ z _ _ _ _
  rw [h]
  unfold jetCut MarkSeries.layer markedLayer chosenPsiCut
  simp only [chosenPsiSeries, map_sum]
  refine Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun t _ => ?_
  unfold chosenMarkedJet
  rw [map_mul, h, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul, map_smul,
    smul_eq_mul, mul_comm]

#print axioms chosenPsiJet_eval
end
end Q484.HeightGrid
