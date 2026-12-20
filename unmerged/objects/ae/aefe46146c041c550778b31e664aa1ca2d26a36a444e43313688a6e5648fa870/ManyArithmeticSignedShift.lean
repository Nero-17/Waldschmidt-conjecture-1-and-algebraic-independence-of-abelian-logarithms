import Q484.JointCrystal.ManyArithmeticSignedNorm
import Q484.SignedFull.DirectFinalJetShiftMass
import Q484.JointCrystal.ManyArithmeticFinalSlot
import Q484.Criterion.WholeSampleBound
import Q484.HeightGrid.ArchNodes
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.HeightGrid Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.Tensor Q484.Smooth Matrix MvPolynomial
set_option maxHeartbeats 1200000
variable {F I J S X₀ Y : Type} [Field F] [NumberField F] [Fintype S] [DecidableEq S]
  [Fintype X₀] [DecidableEq X₀] {L bits w : ℕ}

theorem manySignedShiftNorm (σ : F →ₐ[ℚ] ℂ) (x : SignedSlot I J S → Fin L) (shift : ℕ)
    (op : Fin bits × Bool → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F))
    (out : Matrix Y X₀ F) (input : Matrix X₀ Y F) (c : F)
    {A B D : ℝ} (ha : ‖σ c‖ ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hs : ∀ t i j, nodeMass σ (L+2*shift) (op t i j) ≤ B)
    (ho : ∀ i j, ‖σ (out i j)‖ ≤ D) (hi : ∀ i j, ‖σ (input i j)‖ ≤ D)
    (p : (Fin bits → Bool) × Y) (q : Y) :
    ‖σ ((c • sliceMatrix (fun z => ((op z).map (fun f => rename signedSlot (finalJetTranslate shift f))).map (eval fun i => ((x i).val : F))) word
      (((manyWordWeight (x ∘ Sum.inr) (fun _ : Fin (2*w) => (none,0,0))) : F) • out) input) p q)‖ ≤
      A * (1 + (L:ℝ)*L^(2*w)) * ((Fintype.card X₀:ℝ)^(bits+1)*D^2*B^bits) := by
  let weight := manyWordWeight (x ∘ Sum.inr) (fun _ : Fin (2*w) => (none,0,0))
  let ops := fun z => ((op z).map (fun f => rename signedSlot (finalJetTranslate shift f))).map (eval fun i => ((x i).val : F))
  have evalRen (f : MvPolynomial (FinalParam I J S) F) :
      eval (fun i => ((x i).val : F)) (rename signedSlot f) =
      eval (fun i => ((x (signedSlot i)).val : F)) f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp only [map_mul,hf,rename_X,eval_X]
  have hh : ∀ t i j, ‖σ (ops t i j)‖ ≤ B := by
    intro t i j
    simp only [ops,Matrix.map_apply,evalRen]
    exact (nodeMass_bound σ L (finalJetTranslate shift (op t i j)) (x ∘ signedSlot)).trans
      ((finalJetTranslate_nodeMass σ L shift (op t i j)).trans (hs t i j))
  have h := sliceMatrix_size ops word out input σ.toRingHom hd hb hh ho hi p q
  simp only [word_length] at h
  have he : sliceMatrix ops word ((weight:F) • out) input =
      (weight:F) • sliceMatrix ops word out input := by
    ext i j : 1
    simp [sliceMatrix,Matrix.smul_mul]
  change ‖σ ((c • sliceMatrix ops word ((weight:F) • out) input) p q)‖ ≤ _
  rw [he,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    map_mul,map_mul,map_intCast,norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul (mul_le_mul ha (manyWordWeight_bound (x ∘ Sum.inr) _) (norm_nonneg _)
    ((norm_nonneg _).trans ha)) h (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans ha) (by positivity))
end Q484.JointCrystal
#print axioms Q484.JointCrystal.manySignedShiftNorm

