import Q484.SingleCrystal.ChainSource
import Q484.SingleCrystal.ChainShiftJetGeometry
namespace Q484.JointCrystal
open Q484.Local Q484.Crystal Finset
open scoped Classical
set_option maxHeartbeats 1800000
variable {P I J A : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A]

def manySampleDiagonal (A : Type) [Fintype A] [DecidableEq A] (K : Finset P) (_ : I) :
    Finset (↥K → A) := univ.image fun a : A => fun _ => a

theorem manySampleDiagonal_inj (f : P → I → A)
    (hf : f ∉ (powersetCard 2 (univ : Finset P)).biUnion
      (fun K => incidenceSamples K (productLoci (manySampleDiagonal (I:=I) A K)))) (i : I) :
    Function.Injective (fun t => f t i) := by
  intro t u he
  by_contra h
  apply hf
  refine mem_biUnion.mpr ⟨{t,u},mem_powersetCard.mpr ⟨subset_univ _,by simp [h]⟩,?_⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  refine mem_image.mpr ⟨f t i,mem_univ _,?_⟩
  funext a
  rcases a with ⟨z,hz⟩
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · rfl
  · exact he

variable {d N : ℕ} [NeZero N] (idx : Fin d ≃ Col I J)
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Blk" => CurveBoxBlock I

theorem manySampleDiagonal_bad (f : P → Blk → Vec)
    (hf : ∀ b, Function.Injective (fun t => f t b))
    (bad : Blk → ZMod N → Finset Vec) {c : ℕ}
    (hc : ∀ r, ∑ b, (bad b r).card ≤ c) (x : Fin d → ZMod N) :
    (univ.filter fun t => ¬curveBoxChartKeep idx bad (x + curveSampleEmbed idx (f t))).card ≤ c := by
  let r := x (idx.symm .scalar)
  let cut := fun b => univ.filter fun t => curveBoxPair idx b x + f t b ∈ bad b r
  refine le_trans (card_le_card (t:=univ.biUnion cut) ?_) (card_biUnion_le.trans ?_)
  · intro t ht
    by_contra hn
    apply (mem_filter.mp ht).2
    intro b hm
    rw [curveSamplePair,Pi.add_apply] at hm
    change _ ∈ bad b (x (idx.symm .scalar) + curveSimultaneous idx (f t) (idx.symm .scalar)) at hm
    rw [curveSimultaneous_scalar,add_zero] at hm
    exact hn (mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,hm⟩⟩)
  · refine le_trans ?_ (hc r)
    apply sum_le_sum
    intro b _
    exact card_le_card_of_injOn (fun t => curveBoxPair idx b x + f t b)
      (fun _ ht => (mem_filter.mp ht).2) (fun _ _ _ _ he => hf b (add_left_cancel he))

#print axioms manySampleDiagonal_inj
#print axioms manySampleDiagonal_bad
end Q484.JointCrystal
