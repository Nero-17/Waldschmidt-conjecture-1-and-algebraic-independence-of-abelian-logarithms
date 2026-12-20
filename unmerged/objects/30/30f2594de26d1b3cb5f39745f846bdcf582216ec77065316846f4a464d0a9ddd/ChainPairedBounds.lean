import Q484.SingleCrystal.ChainHalf
import Q484.SingleCrystal.ChainSource
import Q484.JointCrystal.ManyNodeFixedPerm

namespace Q484.JointCrystal
open Q484.MovingCompare Q484.Local Q484.Crystal Q484.Height NumberField Finset
open scoped Classical
set_option maxHeartbeats 1200000

theorem curveBallNonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ ballThreshold K := by
  apply Real.log_nonneg
  apply one_le_mul_of_one_le_of_one_le
  · exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  · apply Real.one_le_rpow _ (by positivity)
    exact_mod_cast (show (1:ℤ) ≤ |NumberField.discr K| from
      (show (0:ℤ) < |NumberField.discr K| from abs_pos.mpr (NumberField.discr_ne_zero K)))

theorem curvePairedCost {K : Type} [Field K] [NumberField K] (s : Finset (FinitePlace K))
    (b d : FinitePlace K → ℝ) (a c : InfinitePlace K → ℝ) :
    coefficientCost s (fun v => b v + d v) (fun v => a v + c v) =
      coefficientCost s b a + coefficientCost s d c := by
  simp only [coefficientCost,add_div,mul_add,sum_add_distrib]
  ring

theorem curvePairedEnvelope {K : Type} [Field K] [NumberField K] {H G : ℝ}
    {u v : K → Prop} (hu : jointEnvelope u H) (hv : jointEnvelope v G) :
    jointEnvelope (fun x => u x ∨ v x) (H+G) := by
  obtain ⟨b,a,hb,ha,bf,af,cost⟩ := hu
  obtain ⟨d,c,hd,hc,df,cf,cost'⟩ := hv
  refine ⟨fun w => b w + d w,fun w => a w + c w,fun w => add_nonneg (hb w) (hd w),
    fun w => add_nonneg (ha w) (hc w),?_,?_,?_⟩
  · rintro w x (h|h)
    · exact (bf w x h).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hd w)))
    · exact (df w x h).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hb w)))
  · rintro w x (h|h)
    · exact (af w x h).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hc w)))
    · exact (cf w x h).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (ha w)))
  · intro s
    rw [curvePairedCost]
    exact add_le_add (cost s) (cost' s)

theorem curvePairedBad {X : Type} [Fintype X] (a b : X → Prop) :
    (univ.filter fun x => ¬(a x ∧ b x)).card ≤
      (univ.filter fun x => ¬a x).card + (univ.filter fun x => ¬b x).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  simp only [mem_union,mem_filter,mem_univ,true_and] at hx ⊢
  tauto

theorem curvePairedTest {X I : Type} [Fintype X] (a b : I → Prop)
    (f g : X → I) (e : X ≃ X) (he : ∀ v, g (e v) = f v) {q : ℕ}
    (ha : (univ.filter fun x => ¬a (f x)).card * (2*q) ≤ Fintype.card X)
    (hb : (univ.filter fun x => ¬b (g x)).card * (2*q) ≤ Fintype.card X) :
    (univ.filter fun x => ¬(a (f x) ∧ b (f x))).card * q ≤ Fintype.card X := by
  have eq : (univ.filter fun x => ¬b (f x)).card = (univ.filter fun x => ¬b (g x)).card := by
    rw [card_filter,card_filter]
    simpa only [he] using Equiv.sum_comp e (fun x => if ¬ b (g x) then (1:ℕ) else 0)
  refine (Nat.mul_le_mul_right _ (curvePairedBad (a ∘ f) (b ∘ f))).trans ?_
  simp only [Function.comp_apply,eq,add_mul] 
  rw [mul_left_comm] at ha hb
  omega

def curveBlockSwap (I : Type) : Equiv.Perm (CurveBoxBlock I) :=
  Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm (Fin 2) (Fin 2))

theorem curveEmbedSwap {I : Type} [LinearOrder I] {N d : ℕ} [NeZero N]
    (h : Fin d ≃ Col I (PairIndex I)) (x : CurveBoxBlock I → Fin 2 → ZMod N) :
    curveSampleEmbed (h.trans manyNodeSwap) (x ∘ curveBlockSwap I) = curveSampleEmbed h x := by
  funext j
  change curveSimultaneous (h.trans manyNodeSwap) (x ∘ curveBlockSwap I) j = curveSimultaneous h x j
  simp only [curveSimultaneous,Equiv.trans_apply]
  cases h j <;> rfl

#print axioms curveEmbedSwap
end Q484.JointCrystal
