import Q484.MixedFull.ProductJet
import Q484.SignedFull.DirectFinalJetShiftMass
import Q484.JointCrystal.ManyArithmeticFinalSlot
import Q484.HeightGrid.ArchNodes

namespace Q484.Signed.Direct
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch Q484.HeightGrid Q484.JointCrystal
open MvPolynomial
variable {G F V I J₀ S : Type} [Field F] [CharZero F] [DecidableEq G] {d J : ℕ}
set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false in
theorem productJet_nodeMass (σ : F →ₐ[ℚ] ℂ) (R : ℕ)
    (a : G → (Fin d → ℕ) → MvPolynomial V F) {B : ℝ} (hb : 0 ≤ B)
    (hp : ∀ y k, (∑ t, k t) ≤ J → nodeMass σ R (a y k) ≤ B)
    (i j : JetIndex d J × G) : nodeMass σ R (productJet J a i j) ≤ B := by
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  have choose (p : Prop) [Decidable p] (f : MvPolynomial V F)
      (hf : nodeMass σ R f ≤ B) : nodeMass σ R (if p then f else 0) ≤ B := by
    split
    · exact hf
    · simpa [nodeMass] using hb
  apply choose
  · apply hp
    refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
    exact (Nat.le_succ _).trans i.1.property

theorem productJet_signedNode_bound (σ : F →ₐ[ℚ] ℂ) {L : ℕ} (shift : ℕ)
    (x : SignedSlot I J₀ S → Fin L)
    (a : G → (Fin d → ℕ) → MvPolynomial (FinalParam I J₀ S) F)
    {B : ℝ} (hb : 0 ≤ B)
    (hp : ∀ y k, (∑ t, k t) ≤ J → nodeMass σ (L+2*shift) (a y k) ≤ B)
    (i j : JetIndex d J × G) :
    ‖σ (eval (fun r => ((x r).val : F))
      (rename signedSlot (finalJetTranslate shift (productJet J a i j))))‖ ≤ B := by
  have evalRen (f : MvPolynomial (FinalParam I J₀ S) F) :
      eval (fun r => ((x r).val : F)) (rename signedSlot f) =
      eval (fun r => ((x (signedSlot r)).val : F)) f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp only [map_mul,hf,rename_X,eval_X]
  rw [evalRen]
  exact (nodeMass_bound σ L (finalJetTranslate shift (productJet J a i j)) (x ∘ signedSlot)).trans
    ((finalJetTranslate_nodeMass σ L shift _).trans (productJet_nodeMass σ _ a hb hp i j))

#print axioms productJet_nodeMass
#print axioms productJet_signedNode_bound
end Q484.Signed.Direct
