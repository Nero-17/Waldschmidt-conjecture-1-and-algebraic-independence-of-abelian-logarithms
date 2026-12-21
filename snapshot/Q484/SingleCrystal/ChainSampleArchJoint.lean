import Q484.SingleCrystal.ChainSource
import Q484.JointCrystal.CurveBoxChartDecode
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Finset NumberField
open scoped Classical NumberField
set_option maxHeartbeats 1900000
variable {I E A₀ A₁ : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁] {d N : ℕ} [NeZero N]
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Grid" => (Fin d → ZMod N)

noncomputable def sampleArchDigits (N : ℕ) : (Fin 2 → ZMod N) ≃ (ZMod N × ZMod N) where
  toFun a := (a 0,a 1)
  invFun z := ![z.1,z.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv z := rfl

theorem curveSampleArchJoint (P Q : E) (hQ : N • Q = P)
    (idx : Fin d ≃ Col I (PairIndex I)) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (π : I → E →+ A₁)
    (proj : ∀ (z : killedBy N E) (i : I), π i z.val = (β.symm ((basis z).1 i)).val)
    {C q : ℕ} (hq : Fintype.card (CurveBoxBlock I)*C*q ≤ N^2)
    (marked : I → A₁ → Prop) (moving : Fin 2 → A₁ → Prop) (fixed : Fin 2 → A₀ → Prop)
    (hm : ∀ i (x : A₁) (e : Vec ≃ ZMod N × ZMod N), ∃ bad : Finset Vec,
      bad.card ≤ C ∧ ∀ a ∉ bad, marked i (x + (β.symm (e a)).val))
    (hu : ∀ j (x : A₁) (e : Vec ≃ ZMod N × ZMod N), ∃ bad : Finset Vec,
      bad.card ≤ C ∧ ∀ a ∉ bad, moving j (x + (β.symm (e a)).val))
    (hf : ∀ j (x : A₀) (e : Vec ≃ ZMod N × ZMod N), ∃ bad : Finset Vec,
      bad.card ≤ C ∧ ∀ a ∉ bad, fixed j (x + (β₀.symm (e a)).val)) :
    ∃ arch : Grid → Prop, (∀ y, (univ.filter fun a => ¬arch (y + curveSampleEmbed idx a)).card * q ≤
      Fintype.card (CurveBoxBlock I → Vec)) ∧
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
  refine ⟨curveBoxChartKeep idx bad,curveTranslatedBad idx bad hcard hq,?_⟩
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
#print axioms curveSampleArchJoint
end Q484.JointCrystal
