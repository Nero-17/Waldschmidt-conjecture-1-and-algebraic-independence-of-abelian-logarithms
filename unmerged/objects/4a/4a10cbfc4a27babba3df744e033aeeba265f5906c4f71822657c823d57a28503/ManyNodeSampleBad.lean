import Q484.SingleCrystal.ChainSource
import Q484.SingleCrystal.ChainPureHalfLocal
import Q484.SingleCrystal.ChainPairedBounds

namespace Q484.JointCrystal
open Q484.Division Q484.Crystal Q484.Height Q484.Readout Finset
open scoped Classical
set_option maxHeartbeats 1200000
variable {I J V : Type} [Fintype I] [DecidableEq I] {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I J)

def manyNodeSampleAccept
    (test : V → CurveBoxBlock I → ZMod N → (Fin 2 → ZMod N) → Prop)
    (v : V) (x : Fin d → ZMod N) : Prop :=
  ∀ b, test v b (x (idx.symm .scalar)) (curveBoxPair idx b x)

theorem manyNodeSampleBad
    (test : V → CurveBoxBlock I → ZMod N → (Fin 2 → ZMod N) → Prop)
    {C q : ℕ} (hcount : ∀ v b r, (univ.filter fun z => ¬test v b r z).card ≤ C)
    (hq : Fintype.card (CurveBoxBlock I)*C*q ≤ N^2) (v : V) (x : Fin d → ZMod N) :
    (univ.filter fun a => ¬manyNodeSampleAccept idx test v (x + curveSampleEmbed idx a)).card * q ≤
      Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (curveTranslatedBad idx (fun b r => univ.filter fun z => ¬test v b r z) (hcount v) hq x)
  intro a ha
  refine mem_filter.mpr ⟨mem_univ _,fun hall => (mem_filter.mp ha).2 ?_⟩
  intro b
  by_contra h
  exact hall b (mem_filter.mpr ⟨mem_univ _,h⟩)

def manyNodePairedAccept (marked : V → I → FullGrid (Fin 2) N → Prop)
    (pureTest : V → Unit → FullGrid (Fin 2) N → Prop) (v : V) (x : Fin d → ZMod N) : Prop :=
  (∀ i, marked v i (curveMarkedSource idx i x)) ∧
    ∀ i, pureTest v i (curvePureSource idx i x)

theorem manyNodePairedBad (marked : V → I → FullGrid (Fin 2) N → Prop)
    (pureTest : V → Unit → FullGrid (Fin 2) N → Prop) {q : ℕ}
    (hm : ∀ v a x, (univ.filter fun y => ¬marked v a (x + gridTorsionEmbed (Fin 2) N y)).card *
      (2*q * Fintype.card I) ≤ Fintype.card (Option (Fin 2) → Fin 2 → ZMod N))
    (hp : ∀ v a x, (univ.filter fun y => ¬pureTest v a (x + gridTorsionEmbed (Fin 2) N y)).card *
      (2*q * Fintype.card Unit) ≤ Fintype.card (Option (Fin 2) → Fin 2 → ZMod N))
    (v : V) (x : Fin d → ZMod N) :
    (univ.filter fun a => ¬manyNodePairedAccept idx marked pureTest v (x + curveSampleEmbed idx a)).card * q ≤
      Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N) := by
  have a := curveVariableProjection idx (marked v) (2*q) (hm v) x
  have b := curvePureVariableProjection idx (pureTest v) (2*q) (hp v) x
  rw [mul_left_comm] at a b
  have h := Nat.add_le_add a b
  rw [← mul_add,← add_mul,← two_mul] at h
  have h' := Nat.le_of_mul_le_mul_left h (by decide : 0 < 2)
  refine le_trans (Nat.mul_le_mul_right _ (le_trans (card_le_card ?_) (card_union_le _ _))) h'
  intro z hz
  have hn := (mem_filter.mp hz).2
  apply mem_union.mpr
  by_cases hm' : ∀ i, marked v i (curveMarkedSource idx i (x + curveSampleEmbed idx z))
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _,fun h => hn ⟨hm',h⟩⟩)
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hm'⟩)

#print axioms manyNodeSampleBad
#print axioms manyNodePairedBad
end Q484.JointCrystal
