import Q484.SingleCrystal.ChainPureSource
import Q484.Local.FiniteCover
import Q484.Division.ReceivingGrid
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Local Q484.Division Q484.Readout Finset
open scoped Classical Fin.CommRing
noncomputable section
set_option maxHeartbeats 2000000
variable {I J : Type} {N d : ℕ} [NeZero N] (h : Fin d ≃ Col I J)

def curvePureProjection (i : Unit) (v : CurveBoxBlock I → Fin 2 → ZMod N) :
    Option (Fin 2) → Fin 2 → ZMod N :=
  fun j => j.elim (-v (.inr (.inr 0))) (fun t => v (.inr (.inl t)))

theorem curvePureProjection_add (i : Unit) (x : Fin d → ZMod N) (v : CurveBoxBlock I → Fin 2 → ZMod N) :
    curvePureSource h i (x + curveSampleEmbed h v) =
      curvePureSource h i x + gridTorsionEmbed (Fin 2) N (curvePureProjection i v) := by
  apply Prod.ext
  · change (⟨(x (h.symm .scalar) + curveSimultaneous h v (h.symm .scalar)).val,_⟩ : Fin N) = _ + 0
    rw [add_zero]
    apply Fin.ext
    simp [curvePureSource]
  · apply Prod.ext
    · change -curveBoxPair h (.inr (.inr 0)) (x + curveSampleEmbed h v) =
        -curveBoxPair h (.inr (.inr 0)) x + -v (.inr (.inr 0))
      rw [curveSamplePair,neg_add]
    · funext j
      exact curveSamplePair h x v (.inr (.inl j))

variable {P : Type} [Fintype P] [DecidableEq P]
local notation "V" => Fin 2 → ZMod N

def curvePurePullLoci (loci : ∀ S : Finset P, Option (Fin 2) → Finset (↥S → V))
    (S : Finset P) (_ : CurveBoxBlock I) : Finset (↥S → V) :=
  let U := univ.biUnion (loci S)
  U ∪ U.image Neg.neg ∪ univ.image (fun a : V => fun _ : ↥S => a)

theorem curvePurePullLoci_size (loci : ∀ S : Finset P, Option (Fin 2) → Finset (↥S → V))
    {B : ℕ} (hl : ∀ S : Finset P, S.card = 2 → ∀ j, (loci S j).card ≤ B*N^2)
    (S : Finset P) (hs : S.card = 2) (b : CurveBoxBlock I) :
    (curvePurePullLoci loci S b).card ≤ (6*B+1)*N^2 := by
  let U := univ.biUnion (loci S)
  have hu : U.card ≤ 3*(B*N^2) := by
    refine card_biUnion_le.trans ((sum_le_sum (s := univ) (fun j _ => hl S hs j)).trans ?_)
    simp
  have hd : (univ.image (fun a : V => fun _ : ↥S => a)).card ≤ N^2 :=
    card_image_le.trans (by simp [Fintype.card_fun])
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hu (card_image_le.trans hu))) hd).trans ?_)
  exact le_of_eq (by ring)

variable [Fintype I] [DecidableEq I]

theorem curvePurePullAvoid (loci : ∀ S : Finset P, Option (Fin 2) → Finset (↥S → V))
    (i : Unit) (f : P → CurveBoxBlock I → V)
    (hf : f ∉ (powersetCard 2 (univ : Finset P)).biUnion
      (fun S => incidenceSamples S (productLoci (curvePurePullLoci loci S)))) :
    (curvePureProjection i ∘ f) ∉ (powersetCard 2 (univ : Finset P)).biUnion
      (fun S => incidenceSamples S (productLoci (loci S))) ∧
    Function.Injective (curvePureProjection i ∘ f) := by
  have avoid (S : Finset P) (hs : S.card = 2) (b : CurveBoxBlock I) :
      (fun a : ↥S => f a.val b) ∉ curvePurePullLoci loci S b := by
    intro hc
    exact hf (mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,
      mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,hc⟩⟩⟩⟩)
  constructor
  · intro hbad
    obtain ⟨S,hs,hm⟩ := mem_biUnion.mp hbad
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp hm).2
    have hmem : (fun a : ↥S => curvePureProjection i (f a.val) j) ∈ univ.biUnion (loci S) :=
      mem_biUnion.mpr ⟨j,mem_univ _,(mem_filter.mp hj).2⟩
    cases j with
    | none =>
      apply avoid S (mem_powersetCard.mp hs).2 (.inr (.inr 0))
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨_,hmem,by funext a; simp [curvePureProjection]⟩))
    | some j =>
      exact avoid S (mem_powersetCard.mp hs).2 (.inr (.inl j))
        (mem_union_left _ (mem_union_left _ hmem))
  · intro a b hab
    by_contra hne
    apply avoid {a,b} (by simp [hne]) (.inr (.inr 0))
    apply mem_union_right
    refine mem_image.mpr ⟨f a (.inr (.inr 0)),mem_univ _,?_⟩
    funext t
    have eq : f a (.inr (.inr 0)) = f b (.inr (.inr 0)) := neg_injective (congrFun hab none)
    rcases mem_insert.mp t.property with h | h
    · rw [h]
    · rw [mem_singleton.mp h,eq]

end
end Q484.JointCrystal

