import Q484.HeightFull.ChosenSignedPsiSlice
import Q484.HeightFull.ChosenSignedPsiGlobal
import Q484.Quant.Support
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open Q484.Tensor
open scoped Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {ι I J₀ C₀ F Y W V Z : Type} [Field F] [CharZero F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] [Fintype Y] {n : ℕ}

theorem finalJetManyPsi_bound (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (Ψ : Z → MvPolynomial (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) F)
    (f : Z → ((MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) → MvPolynomial (ι × Fin 3) F)
    (scalar : Y → F) (tor : Y → J₀ → Fˣ)
    (shift B J d deg b₀ den : ℕ) (cost coeffBound M D : ℝ)
    (hdeg : ∀ u, (Ψ u).totalDegree ≤ deg)
    (hcoef : ∀ u l, l ∈ (Ψ u).support → ‖σ ((Ψ u).coeff l)‖ ≤ coeffBound)
    (hd : ∀ u l, l ∈ (Ψ u).support → (f u l).totalDegree ≤ d)
    (hden : ∀ u l, l ∈ (Ψ u).support → 0 < den)
    (hlog : ∀ u l, l ∈ (Ψ u).support →
      Real.log (max 1 (simplexMass (MvPolynomial.map σ.toRingHom (C (den:F)*f u l)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map σ.toRingHom
        (monomial (finalJetPsiEll l) ((Ψ u).coeff l))))) + 2*cost)
    (hχ : ∀ i, (χ i).totalDegree ≤ 1) (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hmχ : ∀ i, nodeMass σ 1 (χ i) ≤ M) (hmq : ∀ i, nodeMass σ 1 (q₀ i) ≤ M)
    (hc : ∀ i, ‖σ (c i)‖ ≤ D) (hz : ∀ y i, ‖σ (z y i)‖ ≤ (B:ℝ))
    {N : ℕ} (a : Y → ℕ) (ha : ∀ y, a y < N) (hx : ∀ y, scalar y = (a y : F)/(N:F))
    {ord : ℕ} (ho' : ord ≠ 0) (ht : ∀ y j, (tor y j : F)^ord = 1)
    (k len : ℕ) (right : Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (lift : Z → Matrix (JetIndex n J × Y) (JetIndex n J × Y) F) (words : W → List Z)
    (out : Matrix V (JetIndex n J × Y) F) (input : Matrix (JetIndex n J × Y) V F)
    (ab bb cb ob ib price : ℝ)
    (hr : ∀ i, ∑ j, ‖σ (right i j)‖ ≤ (2:ℝ)^bb)
    (hl : ∀ u i, ∑ j, ‖σ (lift u i j)‖ ≤ (2:ℝ)^cb)
    (hlen : ∀ w, (words w).length ≤ len)
    (ho : ∀ y, ∑ i, ‖σ (out y i)‖ ≤ (2:ℝ)^ob) (hi : ∀ i j, ‖σ (input i j)‖ ≤ (2:ℝ)^ib)
    (hcost : 1 + ob + ((len:ℝ) * max 0 (1 + max (ab+bb) cb) + ib) ≤ price) :
    let s := fun u => (Ψ u).support
    let power := fun _ : Z => @finalJetPsiScalar (MarkIndex I J₀) (ι × Fin 3) J₀
    let expo := fun _ : Z => @finalJetPsiWeight (MarkIndex I J₀) (ι × Fin 3) J₀
    let factor := fun (_ : Z) (l : (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) =>
      rename (Sum.inl : MarkIndex I J₀ → FinalParam I J₀ C₀) (monomial (finalJetPsiMark l) (1:F))
    let H := Real.exp (Real.log b₀ + Real.log (max 1 coeffBound) + 2*cost)
    let C₁ := ((1+2*shift:ℕ):ℝ)^deg
    let L := 1 + 2*shift
    let A := (((n:ℝ)+1)*(1+Fintype.card ((ι × Fin 3) ⊕ FinalParam I J₀ C₀) *
        ((6+D)*(2*(1+(n₀:ℝ)+M))) * ((d+J*4:ℕ):ℝ)))^J * H *
        ((max L (max B 1):ℕ):ℝ)^(d+J*4)
    let E := ((J:ℝ)+1)^n * (2:ℝ)^deg *
      (1 * max 1 ((deg:ℝ)*(2*(1+(n₀:ℝ)+M)))^J) * (L:ℝ)^J
    let P := fun u => Matrix.of fun a b : JetIndex n J × Y =>
      finalJetTranslate shift (∑ l ∈ s u, factor u l * productJet J (fun y =>
        jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u l))
          (finalJetExtra e (scalar y) (power u l) (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo u l) (tor y)))) a b)
    ((Fintype.card (JetIndex n J) : ℝ) * ((((deg:ℝ)+1)^Fintype.card (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool))) * (((J:ℝ)+1)^n * A * E) * C₁) ≤ (2:ℝ)^ab) →
    ∀ (l : W × V) (j : V),
    let ops := fun u => (P u * right.map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) +
      (lift u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F)).map (rename signedSlot)
    nodeMass σ 1 (sliceMatrix ops words
      (manyScalarPolynomial F C₀ (SignedSlot I J₀ C₀) k Sum.inr • out.map C) (input.map C) l j) ≤
      (2:ℝ)^price := by
  intro s power expo factor H C₁ L A E P hbound
  refine finalJetManyPsi_slice σ curve u₀ n₀ row col χ q₀ label e c z Ψ f scalar tor shift B J d deg b₀ den
    cost coeffBound M D hdeg hcoef hd hden hlog hχ hq hM hD hmχ hmq hc hz a ha hx ho' ht
    k len right lift words out input ab bb cb ob ib price hr hl hlen ho hi hcost ?_
  intro u
  have hc' : ((s u).card : ℝ) ≤ ((deg:ℝ)+1)^Fintype.card (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) := by
    exact_mod_cast Q484.Quant.supportCardBound (Ψ u) (hdeg u)
  have hE := chosen_signed_psi_global n n₀ J L hM (hdeg u)
  have hA : 0 ≤ A := by unfold A H; positivity
  have hC : 0 ≤ C₁ := by unfold C₁; positivity
  have hE' : 0 ≤ E := by unfold E; positivity
  refine le_trans ?_ hbound
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hC) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE
    (mul_nonneg (by positivity) hA)) (Nat.cast_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right hc' (mul_nonneg (mul_nonneg (by positivity) hA) hE')
#print axioms finalJetManyPsi_bound
end Q484.Signed.Direct
