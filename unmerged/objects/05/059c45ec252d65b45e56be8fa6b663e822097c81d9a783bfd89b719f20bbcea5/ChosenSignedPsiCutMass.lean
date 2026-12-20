import Q484.HeightFull.ChosenSignedFixedPiece
import Q484.HeightFull.ChosenSignedPsiCutRows
import Q484.HeightFull.ChosenSignedFixedSplit
namespace Q484.Signed.Direct
open Q484.Tensor Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Mixed Q484.Smooth Q484.Arch MvPolynomial
open scoped Classical
set_option maxHeartbeats 2600000
variable {F Y I J₀ S U T V W : Type} [NormedField F] [NumberField F] [DecidableEq Y] [Fintype Y]
    [Fintype I] [Fintype J₀] [Fintype S] [DecidableEq (Col I J₀)] {n J : ℕ}

theorem finalJetFixed_cut_mass (σ : F →ₐ[ℚ] ℂ) (re : Fin n ≃ Col I J₀)
    (cut : ℕ) (terms : U → ℕ → Finset T)
    (q : U → ℕ → T → MvPolynomial (ChosenGenerator I J₀) F)
    (P : U → ℕ → T → (ChosenGenerator I J₀ →₀ ℕ) →
      Matrix (JetIndex n J × Y) (JetIndex n J × Y) (MvPolynomial (FinalParam I J₀ S) F))
    (c : Fin 2 → F) (z : Y → Fin 2 × Fin 3 → F)
    (d : ℕ) (B M : ℝ)
    (hB : ∀ j, ‖σ (c j)‖ ≤ B) (hM : ∀ y i, ‖σ (z y i)‖ ≤ M)
    (hd : ∀ u h, h ∈ Finset.range (cut+1) → ∀ t ∈ terms u h, (q u h t).totalDegree ≤ d)
    (A R fixedCost countCost : ℝ) (hj : (J:ℝ)+1 ≤ (2:ℝ)^R)
    (hp : ∀ u h, h ∈ Finset.range (cut+1) → ∀ t ∈ terms u h, ∀ m ∈ (q u h t).support,
      ∀ i, ∑ j, nodeMass σ 1 (rename signedSlot (P u h t m i j)) ≤ (2:ℝ)^A)
    (hc : ∀ u, (∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms u h, ((q u h t).support.card : ℝ)) ≤ (2:ℝ)^countCost)
    (hfixed : (((n:ℝ)+1)*(1+Fintype.card (Fin 2 × Fin 3)*(6+B)*((d+J*2:ℕ):ℝ)))^J *
      1 * (max M 1)^(d+J*2) ≤ (2:ℝ)^fixedCost)
    (w len : ℕ) (right : Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (lift : U → Matrix (JetIndex n J × Y) (JetIndex n J × Y) F) (words : W → List U)
    (out : Matrix V (JetIndex n J × Y) F) (input : Matrix (JetIndex n J × Y) V F)
    (bb cb ob ib price : ℝ)
    (hr : ∀ i, ∑ j, ‖σ (right i j)‖ ≤ (2:ℝ)^bb)
    (hl : ∀ u i, ∑ j, ‖σ (lift u i j)‖ ≤ (2:ℝ)^cb)
    (hlen : ∀ v, (words v).length ≤ len)
    (ho : ∀ y, ∑ i, ‖σ (out y i)‖ ≤ (2:ℝ)^ob) (hi : ∀ i j, ‖σ (input i j)‖ ≤ (2:ℝ)^ib)
    (hcost : 1 + ob + ((len:ℝ) * max 0 (1 + max (A+((n:ℝ)*R+fixedCost)+countCost+bb) cb) + ib) ≤ price) :
    let fixed := fun (m : ChosenGenerator I J₀ →₀ ℕ) y => aeval (finalJetFixedFamily re (z y) c) (psiFixedPoly F m)
    let B₁ := fun m => productJet J (fun y k => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (fixed m y))
    let Q := fun u h t m => P u h t m * (B₁ m).map (C : F →+* MvPolynomial (FinalParam I J₀ S) F)
    let total := fun u => ∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms u h, ∑ m ∈ (q u h t).support, Q u h t m
    let ops := fun u => (total u * right.map (C : F →+* MvPolynomial (FinalParam I J₀ S) F) +
      (lift u).map (C : F →+* MvPolynomial (FinalParam I J₀ S) F)).map (rename signedSlot)
    ∀ (l : W × V) (j : V), nodeMass σ 1 (sliceMatrix ops words
      (manyScalarPolynomial F S (SignedSlot I J₀ S) w Sum.inr • out.map C) (input.map C) l j) ≤
      (2:ℝ)^price := by
  intro fixed B₁ Q total ops l j
  refine signed_lifted_bits σ w total (fun _ => right) lift words out input
    (fun _ => (2:ℝ)^(A+((n:ℝ)*R+fixedCost)+countCost)) (fun _ => (2:ℝ)^bb) (fun _ => (2:ℝ)^cb)
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    (signed_psi_cut_rows σ cut terms q Q ?_ hc) (fun _ => hr) hl (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ => le_rfl) hlen ho hi hcost l j
  intro u h hh t ht m hm i
  refine finalJetFixed_piece_row σ (P u h t m) (fixed m) i hj (hp u h hh t ht m hm i) ?_
  intro y k hk
  unfold fixed
  rw [finalJetFixedFamily_algebraicJet]
  have hb := (norm_nonneg _).trans (hB 0)
  refine le_trans (signed_fixed_word_mass σ (finalJetFixedField re c) (psiFixedPoly F m) (z y)
    J d 1 (6+B) M ((psiSplit_degrees (q u h t) m hm).2.trans (hd u h hh t ht))
    (finalJetFixedField_degree re c) (by positivity) ?_ (finalJetFixedField_mass_sharp σ re c hB)
    (hM y) k hk) hfixed
  rw [gridNodeSimplex,psiFixedPoly,map_monomial,map_one]
  exact (simplexMass_monomial _ _).trans (by simp)
#print axioms finalJetFixed_cut_mass
end Q484.Signed.Direct
