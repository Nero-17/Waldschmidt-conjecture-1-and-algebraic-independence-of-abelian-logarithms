import Q484.HeightFull.OrbitShiftSelect
import Q484.SingleCrystal.ChainSource
namespace Q484.Signed.Direct
open Q484.Height Q484.Crystal Q484.JointCrystal Finset
open scoped Classical
noncomputable section
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
  (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "A" => ((I ⊕ (Bool × Fin 2)) → ZMod N × ZMod N)
local notation "B" => (CurveBoxBlock I → Fin 2 → ZMod N)

def psiOrbitReindex : A ≃ B where
  toFun a b k :=
    let p := match b with
      | .inl i => a (.inl i)
      | .inr (.inl j) => a (.inr (true,j))
      | .inr (.inr j) => a (.inr (false,j))
    if k = 0 then p.1 else p.2
  invFun b i :=
    let j : CurveBoxBlock I := match i with
      | .inl i => .inl i
      | .inr (true,j) => .inr (.inl j)
      | .inr (false,j) => .inr (.inr j)
    (b j 0,b j 1)
  left_inv a := by
    funext i
    rcases i with i|⟨s,j⟩
    · rfl
    · cases s <;> rfl
  right_inv b := by
    funext j k
    rcases j with i|(i|i) <;> fin_cases k <;> rfl

theorem psiOrbitDenCount {q : ℕ} (good : Rows → Prop) (bad : Finset Rows)
    (hbad : ∀ y, y ∉ bad ↔ good y)
    (h : ∀ x, (univ.filter fun b : B => ¬ good (x + curveSampleEmbed e b)).card * q ≤ Fintype.card B) :
    ∀ x, (univ.filter fun a : A => x + orbitShiftRow e a ∈ bad).card * q ≤ Fintype.card A := by
  intro x
  let f : A ≃ B := psiOrbitReindex
  have eq (a : A) : curveSampleEmbed e (f a) = orbitShiftRow e a := by
    funext i
    change curveSimultaneous e (f a) i = _
    unfold curveSimultaneous orbitShiftRow
    cases e i <;> rfl
  have hc : (univ.filter fun a : A => x + orbitShiftRow e a ∈ bad).card =
      (univ.filter fun b : B => ¬ good (x + curveSampleEmbed e b)).card := by
    apply Finset.card_equiv f
    intro a
    simp only [mem_filter,mem_univ,true_and,eq,← hbad,not_not]
  rw [hc,Fintype.card_congr f]
  exact h x
#print axioms psiOrbitDenCount
end
end Q484.Signed.Direct
