import Q484.SignedFull.DirectFinalJetProductHeight
import Q484.HeightFull.ChosenIdealWord
import Q484.JointCrystal.ManyArithmeticFinalSlot
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.Tensor
open Q484.HeightGrid Q484.Smooth NumberField MvPolynomial
variable {I J S F : Type} [Field F] [NumberField F]

theorem manyScalarPolynomial_integral (w : ℕ) :
    gridIdealClear ⊤ (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr) := by
  classical
  let a : Option (Letter S) → SignedSlot I J S := Sum.inr
  let P : MvPolynomial (SignedSlot I J S) (𝓞 F) :=
    1 - X (a none) * X (a (some (none,0,0))) ^ (2*w)
  intro m z _
  refine ⟨z * P.coeff m, ?_⟩
  rw [map_mul, ← coeff_map]
  simp [P,a,manyScalarPolynomial]

theorem signedSlot_slice_ideal (w : ℕ)
    {Z W X₀ Y : Type} [Fintype X₀] [DecidableEq X₀]
    (op : Z → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F))
    (words : W → List Z) (out : Matrix Y X₀ F) (input : Matrix X₀ Y F)
    {D dout din : Ideal (𝓞 F)} {n : ℕ}
    (hop : ∀ z i j, gridIdealClear D (rename signedSlot (op z i j)))
    (ho : ∀ i j, IdealClears dout (out i j))
    (hi : ∀ i j, IdealClears din (input i j))
    (hl : ∀ u, (words u).length ≤ n) (l : W × Y) (k : Y) :
    gridIdealClear (dout * (D^n * din))
      (sliceMatrix (fun z => (op z).map (rename signedSlot)) words
        (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr • out.map C) (input.map C) l k) := by
  simp only [sliceMatrix, Matrix.of_apply]
  refine gridIdealClear.matrix_mul ?_ (gridIdealClear.matrix_mul ?_ ?_) _ _
  · intro i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    simpa using (manyScalarPolynomial_integral (I:=I) (J:=J) (S:=S) (F:=F) w).mul
      (gridIdealClear.of_scalar (ho i j))
  · exact gridIdealClear.wordBound (ops:=fun z => (op z).map (rename signedSlot))
      hop _ (hl l.1)
  · exact fun i j => gridIdealClear.of_scalar (hi i j)

#print axioms signedSlot_slice_ideal
end Q484.JointCrystal

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial NumberField
open Q484.HeightGrid Q484.Smooth Q484.JointCrystal Q484.Arch Q484.Tensor
noncomputable section
set_option maxHeartbeats 600000
variable {Y U F : Type} [Field F] [DecidableEq Y]

variable {ι I J₀ C₀ : Type} [NumberField F] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (f : U → MvPolynomial (ι × Fin 3) F)


private theorem signedSliceNorm_mul {A B : Ideal (𝓞 F)} (ha : A ≠ ⊥) (hb : B ≠ ⊥) :
    normalizedLogNorm (A * B) = normalizedLogNorm A + normalizedLogNorm B := by
  have hn {D : Ideal (𝓞 F)} (h : D ≠ ⊥) : (Ideal.absNorm D : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h)
  unfold normalizedLogNorm
  rw [map_mul, Nat.cast_mul, Real.log_mul (hn ha) (hn hb), add_div]

theorem signedSliceNorm {D dout din : Ideal (𝓞 F)} (hD : D ≠ ⊥) (ho : dout ≠ ⊥)
    (hi : din ≠ ⊥) (len : ℕ) :
    normalizedLogNorm (dout * (D^len * din)) =
      normalizedLogNorm dout + (len * normalizedLogNorm D + normalizedLogNorm din) := by
  have hp : D^len ≠ ⊥ := pow_ne_zero _ hD
  rw [signedSliceNorm_mul ho (mul_ne_zero hp hi), signedSliceNorm_mul hp hi]
  unfold normalizedLogNorm
  rw [map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc]

theorem finalJetSigned_slice_ideal (L J : ℕ) {d : ℕ} {H G R : ℝ}
    (hd : ∀ u, (f u).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ u m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u)).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (hz : jointEnvelope (K := F) (fun a => ∃ y i, z y i = a) R) 
    [Fintype Y] {W B : Type} (w len : ℕ) (words : W → List U)
    (out : Matrix B (JetIndex n J × Y) F) (input : Matrix (JetIndex n J × Y) B F)
    {dout din : Ideal (𝓞 F)} (hdo : dout ≠ ⊥) (hdi : din ≠ ⊥)
    (ho : ∀ i j, IdealClears dout (out i j)) (hi : ∀ i j, IdealClears din (input i j))
    (hl : ∀ u, (words u).length ≤ len) :
    let op := fun u => (productJet J (fun y k =>
      finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u) k)).map (finalJetTranslate L)
    let price := finalJetPrice (FinalParam I J₀ C₀) ι n J d H G R
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ price ∧
      (∀ u i j, gridIdealClear D (rename signedSlot (op u i j))) ∧
      dout * (D^len * din) ≠ ⊥ ∧
      normalizedLogNorm (dout * (D^len * din)) ≤
        normalizedLogNorm dout + (len * price + normalizedLogNorm din) ∧
      ∀ l k, gridIdealClear (dout * (D^len * din))
        (sliceMatrix (fun u => (op u).map (rename signedSlot)) words
          (manyScalarPolynomial F C₀ (SignedSlot I J₀ C₀) w Sum.inr • out.map C) (input.map C) l k) := by
  intro op price
  obtain ⟨D,hD,hcost,clear⟩ := finalJetSigned_ideal curve u₀ n₀ row col χ q₀ label e c z f
    L J hd hχ hq hf hw hz
  refine ⟨D,hD,hcost,clear,mul_ne_zero hdo (mul_ne_zero (pow_ne_zero _ hD) hdi),?_,
    signedSlot_slice_ideal w op words out input clear ho hi hl⟩
  rw [signedSliceNorm hD hdo hdi]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)) le_rfl)

#print axioms finalJetSigned_slice_ideal
end
end Q484.Signed.Direct
