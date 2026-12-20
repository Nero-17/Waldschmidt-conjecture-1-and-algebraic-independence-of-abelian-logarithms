import Q484.HeightFull.ChosenTransportMatrix
import Q484.HeightFull.JetBaseValue

namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {F K A V : Type} [Field F] [Field K] [Fintype A] {d : ℕ}

private theorem chosenPartialMap {R : Type} [CommRing R] (φ : R →+* K)
    (j : A) (P : MvPolynomial A R) :
    MvPolynomial.map φ (pderiv j P) = pderiv j (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | mul_X P i h =>
    by_cases hi : i = j
    · subst i
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        MvPolynomial.map_X, pderiv_X_self, map_one, h]
    · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        MvPolynomial.map_X, pderiv_X_of_ne hi, map_zero, h]

private theorem chosenWordMap {R : Type} [CommRing R] (φ : R →+* K)
    (W : Fin d → A → MvPolynomial A R) {m : ℕ} (a : Fin m → Fin d) (P : MvPolynomial A R) :
    MvPolynomial.map φ (wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a P) =
      wordDeriv (fun i p => ∑ j, MvPolynomial.map φ (W i j) * pderiv j p) a
        (MvPolynomial.map φ P) := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih =>
    rw [wordDeriv, wordDeriv, ih]
    simp only [map_sum, map_mul, chosenPartialMap]

def chosenSymbolicJet (W : Fin d → A → MvPolynomial A (MvPolynomial V F))
    (q : MvPolynomial A (MvPolynomial V F)) (x : A → MvPolynomial V F)
    (k : Fin d → ℕ) : MvPolynomial V F :=
  wordCoefficient (fun a : Fin (∑ i, k i) → Fin d =>
    C (((∑ i, k i).factorial : F)⁻¹) *
      eval x (wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a q)) k

theorem chosenSymbolicJet_eval (φ : F →+* K) (z : V → K)
    (W : Fin d → A → MvPolynomial A (MvPolynomial V F))
    (q : MvPolynomial A (MvPolynomial V F)) (x : A → MvPolynomial V F)
    (k : Fin d → ℕ) :
    let ψ := eval₂Hom φ z
    ψ (chosenSymbolicJet W q x k) =
      eval (ψ ∘ x) (mixedJetPoly (fun i j => MvPolynomial.map ψ (W i j))
        (fun _ : Unit => MvPolynomial.map ψ q) () k) := by
  intro ψ
  have he (p : MvPolynomial A (MvPolynomial V F)) :
      ψ (eval x p) = eval (ψ ∘ x) (MvPolynomial.map ψ p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | mul_X p i h => simp only [map_mul, MvPolynomial.map_X, eval_X, h, Function.comp_apply]
  unfold chosenSymbolicJet mixedJetPoly zeroWordSum wordCoefficient
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  split
  · rw [map_mul, map_mul, he, chosenWordMap, eval_C]
    simp [ψ]
  · simp

variable {I J : Type} [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
  (e : Fin d ≃ Col I J) (row col : J → I)

def chosenMarkedField (W : Col I J → A → MvPolynomial A F) (i : Fin d) (j : A) :
    MvPolynomial A (MvPolynomial (MarkParam I J) F) :=
  ∑ t, C (chosenTransportMatrix row col F t (e i)) * MvPolynomial.map C (W t j)

def chosenMarkedJet (W : Col I J → A → MvPolynomial A F)
    (q : MvPolynomial A F) (x : A → F) (k : Fin d → ℕ) : MvPolynomial (MarkParam I J) F :=
  chosenSymbolicJet (chosenMarkedField e row col W) (MvPolynomial.map C q) (C ∘ x) k

theorem chosenMarkedJet_eval (φ : F →+* K) (z : MarkParam I J → K)
    (W : Col I J → A → MvPolynomial A F) (q : MvPolynomial A F) (x : A → F) (k : Fin d → ℕ) :
    eval₂Hom φ z (chosenMarkedJet e row col W q x k) =
      eval (φ ∘ x) (mixedJetPoly
        (fun i j => ∑ t, C (shearMatrix row col z t (e i)) * MvPolynomial.map φ (W t j))
        (fun _ : Unit => MvPolynomial.map φ q) () k) := by
  unfold chosenMarkedJet
  rw [chosenSymbolicJet_eval]
  let ψ := eval₂Hom φ z
  have hm (p : MvPolynomial A F) :
      MvPolynomial.map ψ (MvPolynomial.map (C : F →+* MvPolynomial (MarkParam I J) F) p) =
      MvPolynomial.map φ p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | mul_X p i h => simp only [map_mul, MvPolynomial.map_X, h]
  have hW (i : Fin d) (j : A) : MvPolynomial.map ψ (chosenMarkedField e row col W i j) =
      ∑ t, C (shearMatrix row col z t (e i)) * MvPolynomial.map φ (W t j) := by
    unfold chosenMarkedField
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_mul, MvPolynomial.map_C, hm]
    have he : ψ (chosenTransportMatrix row col F t (e i)) = shearMatrix row col z t (e i) :=
      congrArg (fun M => M t (e i)) (chosenTransportMatrix_map row col φ z)
    rw [he]
  have hx : ψ ∘ (C ∘ x) = φ ∘ x := by funext j; simp [ψ]
  simp only [ψ] at hW hx hm
  simp only [hW, hx, hm]

#print axioms chosenMarkedJet_eval
#print axioms chosenSymbolicJet_eval
end
end Q484.HeightGrid
