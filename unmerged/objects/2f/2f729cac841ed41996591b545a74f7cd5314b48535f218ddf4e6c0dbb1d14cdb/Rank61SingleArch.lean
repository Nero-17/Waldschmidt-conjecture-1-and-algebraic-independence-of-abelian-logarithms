import Q484.SingleCrystal.ChainSampleArchJoint
import Q484.HeightFull.Rank61SingleSampleFees
import Q484.HeightFull.Rank61SingleBadFold

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.JointCrystal Finset NumberField
open scoped Classical NumberField
set_option maxHeartbeats 1900000
variable {I E A₀ A₁ : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁] {d D N p : ℕ} [NeZero N]
local notation "Vec" => (Fin 2 → ZMod N)
theorem rank61SingleArch (P Q : E) (hQ : N • Q = P)
    (e : Fin d ≃ SingleCol I (PairIndex I)) (idx : Fin D ≃ Col I (PairIndex I)) (t₀ : Fin (p^2) ↪ ZMod N × ZMod N) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (π : I → E →+ A₁)
    (proj : ∀ (z : killedBy N E) (i : I), π i z.val = (β.symm ((basis z).1 i)).val)
    {C : ℕ}
    (marked : I → A₁ → Prop) (moving : Fin 2 → A₁ → Prop) (fixed : Fin 2 → A₀ → Prop)
    (hm : ∀ i (x : A₁) (e : Vec ≃ ZMod N × ZMod N), ∃ bad : Finset Vec,
      bad.card ≤ C ∧ ∀ a ∉ bad, marked i (x + (β.symm (e a)).val))
    (hu : ∀ j (x : A₁) (e : Vec ≃ ZMod N × ZMod N), ∃ bad : Finset Vec,
      bad.card ≤ C ∧ ∀ a ∉ bad, moving j (x + (β.symm (e a)).val))
    (hf : ∀ j (x : A₀) (e : Vec ≃ ZMod N × ZMod N), ∃ bad : Finset Vec,
      bad.card ≤ C ∧ ∀ a ∉ bad, fixed j (x + (β₀.symm (e a)).val)) :
    ∃ arch : (Fin D → ZMod N) → Prop,
      (∀ x : Fin d → ZMod N, ((univ.map (rank61SingleSample e t₀)).filter fun y =>
        ¬ arch ((x+y) ∘ e.symm ∘ collapseCol ∘ idx)).card ≤ Fintype.card (CurveBoxBlock I) * C) ∧
    ∀ y, arch y →
      let z := curveModelDecode N P Q hQ basis β₀ β (y ∘ idx.symm)
      let t := curveModelMarked N P z.1
      N • t = (y (idx.symm .scalar)).val • P ∧
      (∀ i, marked i (π i t)) ∧ (∀ j, moving j (z.2.2 j).val) ∧ (∀ j, fixed j (z.2.1 j).val) := by
  choose a ha ga using fun i (r : ZMod N) =>
    hm i (r.val • π i Q) ((Equiv.neg Vec).trans (sampleArchDigits N))
  choose b hb gb using fun j => hu j 0 (sampleArchDigits N)
  choose c hc gc using fun j => hf j 0 (sampleArchDigits N)
  let bad : CurveBoxBlock I → ZMod N → Finset Vec :=
    Sum.elim a (Sum.elim (fun j _ => b j) (fun j _ => c j))
  have hcard : ∀ i r, (bad i r).card ≤ C := by
    rintro (i | (j | j)) r
    · exact ha i r
    · exact hb j
    · exact hc j
  have bound (r : ZMod N) : ∑ i, (rank61SingleBadFold bad i r).card ≤
      Fintype.card (CurveBoxBlock I) * C := by
    refine (rank61SingleBadFold_card bad r).trans ?_
    simpa only [sum_const, card_univ, smul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => hcard i r))
  refine ⟨curveBoxChartKeep idx bad, ?_, ?_⟩
  · intro x
    let except := univ.filter fun y : Fin d → ZMod N =>
      ¬ curveBoxChartKeep idx bad (y ∘ e.symm ∘ collapseCol ∘ idx)
    have cut := rank61SingleSampleFees e t₀ (fun _ : Unit => rank61SingleBadFold bad)
      (fun _ => bound) (fun _ => except)
      (fun _ y hy h => (mem_filter.mp h).2 (rank61SingleBadFold_keep e idx bad y hy)) () x
    refine le_trans (card_le_card ?_) cut
    intro y hy
    obtain ⟨hu,hn⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hu,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  intro y hy z t
  refine ⟨?_,?_,?_,?_⟩
  · let s := (columnSplit I N (y ∘ idx.symm)).1
    change N • curveModelMarked N P ((markedCoordinates N P Q hQ).symm (s.1,basis.symm s.2)) =
      s.1.val • P
    rw [curveModelMarked_coordinates,smul_add,show N • (basis.symm s.2).val = 0 from
      (basis.symm s.2).property,add_zero,smul_comm,hQ]
  · intro i
    unfold t z
    rw [curveBoxDecode_marked P Q hQ idx basis β₀ β π proj]
    exact ga i _ _ (hy (.inl i))
  · intro j
    have h := gb j _ (hy (.inr (.inl j)))
    rw [zero_add] at h
    exact h
  · intro j
    have h := gc j _ (hy (.inr (.inr j)))
    rw [zero_add] at h
    exact h
#print axioms rank61SingleArch
end Q484.HeightGrid

