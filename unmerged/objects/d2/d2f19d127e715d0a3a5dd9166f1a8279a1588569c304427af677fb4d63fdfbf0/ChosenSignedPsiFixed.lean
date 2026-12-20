import Q484.HeightFull.ChosenSignedPsiRow
import Q484.HeightFull.ChosenSignedFixedRows
import Q484.HeightFull.ChosenSignedFixedProduct
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open Q484.Tensor
open scoped Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {ι I J₀ C₀ F Y W V Z : Type} [Field F] [CharZero F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] [Fintype Y] {n : ℕ}

theorem finalJetManyPsi_fixed (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (scale : I → F)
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
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hs : ∀ i, ‖(σ (scale i))⁻¹‖ ≤ M)
    (hc : ∀ i, ‖σ (c i)‖ ≤ D) (hz : ∀ y i, ‖σ (z y i)‖ ≤ (B:ℝ))
    {N : ℕ} (a : Y → ℕ) (ha : ∀ y, a y < N) (hx : ∀ y, scalar y = (a y : F)/(N:F))
    {ord : ℕ} (ho' : ord ≠ 0) (ht : ∀ y j, (tor y j : F)^ord = 1)
    (fixed : Z → Y → MvPowerSeries (Fin n) F) (fixedCost : ℝ)
    (hfixed : ∀ u y (k : Fin n → ℕ), (∑ i, k i) ≤ J →
      ‖σ (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (fixed u y))‖ ≤ (2:ℝ)^fixedCost)
    (k len : ℕ) (right : Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (lift : Z → Matrix (JetIndex n J × Y) (JetIndex n J × Y) F) (words : W → List Z)
    (out : Matrix V (JetIndex n J × Y) F) (input : Matrix (JetIndex n J × Y) V F)
    (R T bb cb ob ib price : ℝ)
    (hT : 1 ≤ T) (hR : 1 ≤ R) (hn : (n:ℝ) ≤ R)
    (hv : (Fintype.card (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)):ℝ) ≤ R)
    (hdt : (d:ℝ) ≤ T) (hjt : (J:ℝ) ≤ T) (hgt : (deg:ℝ) ≤ T)
    (hxr : ((n:ℝ)+1)*(1+Fintype.card ((ι × Fin 3) ⊕ FinalParam I J₀ C₀) *
        ((6+D)*(2*(1+(n₀:ℝ)+(1+M)))) * ((d+J*4:ℕ):ℝ)) ≤ (2:ℝ)^R)
    (hyr : ((max (1+2*shift) (max B 1):ℕ):ℝ) ≤ (2:ℝ)^R)
    (hzr : max 1 ((deg:ℝ)*(2*(1+(n₀:ℝ)+(1+M)))) ≤ (2:ℝ)^R)
    (hht : Real.exp (Real.log b₀ + Real.log (max 1 coeffBound) + 2*cost) ≤ (2:ℝ)^T)
    (hjr : (J:ℝ)+1 ≤ (2:ℝ)^R) (hgr : (deg:ℝ)+1 ≤ (2:ℝ)^R)
    (hr : ∀ i, ∑ j, ‖σ (right i j)‖ ≤ (2:ℝ)^bb)
    (hl : ∀ u i, ∑ j, ‖σ (lift u i j)‖ ≤ (2:ℝ)^cb)
    (hlen : ∀ w, (words w).length ≤ len)
    (ho : ∀ y, ∑ i, ‖σ (out y i)‖ ≤ (2:ℝ)^ob) (hi : ∀ i j, ‖σ (input i j)‖ ≤ (2:ℝ)^ib)
    (hcost : 1 + ob + ((len:ℝ) * max 0 (1 + max (16*T*R^2+((n:ℝ)*R+fixedCost+bb)) cb) + ib) ≤ price) :
    let χ := finalJetMarkedChi (J:=J₀) (S:=C₀) scale
    let q₀ := finalJetMarkedQ (J:=J₀) (S:=C₀) F
    let s := fun u => (Ψ u).support
    let power := fun _ : Z => @finalJetPsiScalar (MarkIndex I J₀) (ι × Fin 3) J₀
    let expo := fun _ : Z => @finalJetPsiWeight (MarkIndex I J₀) (ι × Fin 3) J₀
    let factor := fun (_ : Z) (l : (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) =>
      rename (Sum.inl : MarkIndex I J₀ → FinalParam I J₀ C₀) (monomial (finalJetPsiMark l) (1:F))
    let P := fun u => Matrix.of fun a b : JetIndex n J × Y =>
      finalJetTranslate shift (∑ l ∈ s u, factor u l * productJet J (fun y =>
        jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u l))
          (finalJetExtra e (scalar y) (power u l) (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo u l) (tor y)))) a b)
    let B₁ := fun u => productJet J (fun t k =>
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (fixed u t))
    ∀ (l : W × V) (j : V),
    let ops := fun u => (P u * (B₁ u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) * right.map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) +
      (lift u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F)).map (rename signedSlot)
    nodeMass σ 1 (sliceMatrix ops words
      (manyScalarPolynomial F C₀ (SignedSlot I J₀ C₀) k Sum.inr • out.map C) (input.map C) l j) ≤
      (2:ℝ)^price := by
  intro χ q₀ s power expo factor P B₁ l j
  have hrow := finalJetManyPsi_row σ curve u₀ n₀ row col scale label e c z Ψ f scalar tor shift B J d deg b₀ den
    cost coeffBound M D hdeg hcoef hd hden hlog hM hD hs hc hz a ha hx ho' ht R T hT hR hn hv hdt hjt hgt hxr hyr hzr hht hjr hgr
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hcard : (Fintype.card (JetIndex n J) : ℝ) ≤ (2:ℝ)^((n:ℝ)*R) := by
    rw [mul_comm (n:ℝ) R, Real.rpow_mul_natCast h₂.le]
    exact (show (Fintype.card (JetIndex n J) : ℝ) ≤ (J:ℝ)^n by exact_mod_cast jetIndex_card_le_pow n J).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans (by linarith) hjr) n)
  have hr' (u : Z) (i : JetIndex n J × Y) :
      ∑ j, ‖σ ((B₁ u * right) i j)‖ ≤ (2:ℝ)^((n:ℝ)*R+fixedCost+bb) := by
    rw [Real.rpow_add h₂, Real.rpow_add h₂]
    refine signed_field_row_mul σ (B₁ u) right i (by positivity) ?_ hr
    refine le_trans (fixed_product_row_abs σ (fixed u) i ((2:ℝ)^fixedCost) ?_)
      (mul_le_mul_of_nonneg_right hcard (by positivity))
    intro b
    simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
    by_cases h : i.2 = b.2 ∧ b.1.val ≤ i.1.val
    · simp only [h, if_true]
      apply hfixed
      refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (b.1.val t))).trans ?_
      exact (Nat.le_succ _).trans i.1.property
    · simp only [h, if_false,map_zero,norm_zero]; positivity
  have heq (u : Z) : P u * (B₁ u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) * right.map C =
      P u * (B₁ u * right).map C := by
    rw [Matrix.mul_assoc]
    congr 1
    ext i j : 1
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  simp_rw [heq]
  exact signed_lifted_bits σ k P (fun u => B₁ u * right) lift words out input
    (fun _ => (2:ℝ)^(16*T*R^2)) (fun _ => (2:ℝ)^((n:ℝ)*R+fixedCost+bb)) (fun _ => (2:ℝ)^cb)
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    hrow hr' hl (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hlen ho hi hcost l j
#print axioms finalJetManyPsi_fixed
end Q484.Signed.Direct
