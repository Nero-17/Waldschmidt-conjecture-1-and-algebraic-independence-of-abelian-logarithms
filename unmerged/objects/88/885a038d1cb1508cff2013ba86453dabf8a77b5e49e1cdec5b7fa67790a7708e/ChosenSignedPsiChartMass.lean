import Q484.HeightFull.ChosenSignedPsiCutMass
import Q484.HeightFull.ChosenSignedPsiCutCount
import Q484.HeightFull.ChosenSignedPsiCutRename
namespace Q484.Signed.Direct
open Q484.Tensor Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Mixed Q484.Smooth Q484.Arch MvPolynomial
open Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 2600000
variable {F Y I J₀ S U T V W : Type} [NormedField F] [NumberField F] [DecidableEq Y] [Fintype Y]
    [Fintype I] [Fintype J₀] [Fintype S] [DecidableEq (Col I J₀)] {n J : ℕ}

theorem finalJetFixed_chart_mass (σ : F →ₐ[ℚ] ℂ) (re : Fin n ≃ Col I J₀)
    {K : PsiAxis I → Type} (g₂ : F) (n₀ : ℕ) (row col : J₀ → I) (unit : PowerSeries F)
    (e : Sigma K ≃ J₀) (p : U → MvPolynomial (Unit × P K) F) (cut : ℕ)
    (P : U → ℕ → (MarkParam I J₀ →₀ ℕ) → (ChosenGenerator I J₀ →₀ ℕ) →
      Matrix (JetIndex n J × Y) (JetIndex n J × Y) (MvPolynomial (FinalParam I J₀ S) F))
    (c : Fin 2 → F) (z : Y → Fin 2 × Fin 3 → F)
    (d : ℕ) (B M : ℝ)
    (hB : ∀ j, ‖σ (c j)‖ ≤ B) (hM : ∀ y i, ‖σ (z y i)‖ ≤ M)
    (A R fixedCost countCost : ℝ) (hj : (J:ℝ)+1 ≤ (2:ℝ)^R)
    (hc : ((cut:ℝ)+1) * (((cut:ℝ)+1)^Fintype.card (MarkParam I J₀) *
      ((d:ℝ)+1)^Fintype.card (ChosenGenerator I J₀)) ≤ (2:ℝ)^countCost)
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
    let series := fun u => psiChartSeries g₂ n₀ row col unit e (p u)
    let terms := fun u => chosenTotalTerms (series u)
    let q := fun u => chosenTotalCoeff (series u)
    (∀ u h, h ∈ Finset.range (cut+1) → ∀ t ∈ terms u h, (q u h t).totalDegree ≤ d) →
    (∀ u h, h ∈ Finset.range (cut+1) → ∀ t ∈ terms u h, ∀ m ∈ (q u h t).support,
      ∀ i, ∑ j, nodeMass σ 1 (rename signedSlot (P u h t m i j)) ≤ (2:ℝ)^A) →
    let fixed := fun (m : ChosenGenerator I J₀ →₀ ℕ) y => aeval (finalJetFixedFamily re (z y) c) (psiFixedPoly F m)
    let B₁ := fun m => productJet J (fun y k => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (fixed m y))
    let pol := fun u h t m => Matrix.of fun i j => rename signedSlot (P u h t m i j)
    let ops := fun u => (∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms u h, ∑ m ∈ (q u h t).support,
      pol u h t m * (B₁ m).map (C : F →+* MvPolynomial (SignedSlot I J₀ S) F)) *
        right.map (C : F →+* MvPolynomial (SignedSlot I J₀ S) F) +
      (lift u).map (C : F →+* MvPolynomial (SignedSlot I J₀ S) F)
    ∀ (l : W × V) (j : V), nodeMass σ 1 (sliceMatrix ops words
      (manyScalarPolynomial F S (SignedSlot I J₀ S) w Sum.inr • out.map C) (input.map C) l j) ≤
      (2:ℝ)^price := by
  intro series terms q hd hp fixed B₁ pol ops
  have h := finalJetFixed_cut_mass σ re cut terms q P c z d B M hB hM hd A R fixedCost countCost hj hp
    (fun u => signed_psi_chart_count g₂ n₀ row col unit e (p u) cut d hc (hd u)) hfixed
    w len right lift words out input bb cb ob ib price hr hl hlen ho hi hcost
  have heq := signed_psi_cut_rename cut terms q P B₁ right lift
  change (fun u => ((∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms u h, ∑ m ∈ (q u h t).support,
    P u h t m * (B₁ m).map (C : F →+* MvPolynomial (FinalParam I J₀ S) F)) *
    right.map (C : F →+* MvPolynomial (FinalParam I J₀ S) F) +
    (lift u).map (C : F →+* MvPolynomial (FinalParam I J₀ S) F)).map (rename signedSlot)) = ops at heq
  rw [← heq]
  exact h
#print axioms finalJetFixed_chart_mass
end Q484.Signed.Direct
