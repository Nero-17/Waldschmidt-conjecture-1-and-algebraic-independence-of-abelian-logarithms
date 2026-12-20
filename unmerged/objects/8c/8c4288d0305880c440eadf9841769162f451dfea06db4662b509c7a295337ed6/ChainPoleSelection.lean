import Q484.SingleCrystal.ChainSource
import Q484.Local.FiniteCover

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Local Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {N : ℕ} [NeZero N] {P : Type} [Fintype P] [DecidableEq P] {G : Type} [AddCommGroup G]

def curvePoleLocus (φ : (Fin 2 → ZMod N) →+ G) (s : Finset G) (K : Finset P) :
    Finset (↥K → (Fin 2 → ZMod N)) :=
  if h : Nonempty ↥K then
    univ.image fun a : (Fin 2 → ZMod N) × (↥K → ↥s) =>
      fun i => a.1 + Function.invFun φ ((a.2 i).val - (a.2 (Classical.choice h)).val)
  else ∅

theorem curvePoleLocus_card (φ : (Fin 2 → ZMod N) →+ G) (s : Finset G) (K : Finset P)
    (hK : K.card = 2) {C : ℕ} (hC : s.card ≤ C) :
    (curvePoleLocus φ s K).card ≤ C^2 * N^2 := by
  unfold curvePoleLocus
  split
  · refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
      ZMod.card,Fintype.card_coe,Fintype.card_coe,hK,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hC _)
  · simp

theorem curvePoleLocus_mem (φ : (Fin 2 → ZMod N) →+ G) (hi : Function.Injective φ)
    (s : Finset G) (K : Finset P) (hK : K.card = 2) (t : ↥K → Fin 2 → ZMod N)
    (x : G) (h : ∀ i, x + φ (t i) ∈ s) : t ∈ curvePoleLocus φ s K := by
  have hn : Nonempty ↥K := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega))
  let j := Classical.choice hn
  rw [curvePoleLocus,dif_pos hn]
  refine mem_image.mpr ⟨(t j,fun i => ⟨_,h i⟩),mem_univ _,?_⟩
  funext i
  change t j + Function.invFun φ (x + φ (t i) - (x + φ (t j))) = t i
  rw [add_sub_add_left_eq_sub,← map_sub,Function.leftInverse_invFun hi _,add_sub_cancel]

theorem curvePoleSelection [DecidableEq G] {B : Type} [Fintype B] [DecidableEq B]
    (φ : B → (Fin 2 → ZMod N) →+ G) (hi : ∀ b, Function.Injective (φ b))
    (s : B → Finset G) (f : P → B → Fin 2 → ZMod N)
    (hf : f ∉ (powersetCard 2 (univ : Finset P)).biUnion
      (fun K => incidenceSamples K (productLoci (fun b => curvePoleLocus (φ b) (s b) K))))
    (x : B → G) :
    (univ.filter fun i => ∃ b, x b + φ b (f i b) ∈ s b).card ≤ Fintype.card B := by
  let cut := fun b => univ.filter fun i => x b + φ b (f i b) ∈ s b
  have hem := product_empty_intersection 1 f (fun K b => curvePoleLocus (φ b) (s b) K)
    (fun b v y => y + φ b v ∈ s b)
    (fun K hk b t ⟨y,hy⟩ => curvePoleLocus_mem _ (hi b) _ K hk t y hy) hf
  have hcut (b : B) : (cut b).card ≤ 1 := by
    by_contra! h
    obtain ⟨K,hs,hK⟩ := Finset.exists_subset_card_eq (show 2 ≤ (cut b).card from h)
    exact hem b K (mem_powersetCard.mpr ⟨subset_univ _,hK⟩)
      ⟨x b,fun i h => (mem_filter.mp (hs h)).2⟩
  have sub : (univ.filter fun i => ∃ b, x b + φ b (f i b) ∈ s b) ⊆ univ.biUnion cut := by
    intro i hi
    obtain ⟨b,hb⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum (s := univ) (fun b _ => hcut b)).trans (by simp)))

end
end Q484.JointCrystal

