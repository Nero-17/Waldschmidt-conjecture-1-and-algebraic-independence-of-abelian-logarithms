import Q484.SingleCrystal.ChainHalfJet
import Q484.SingleCrystal.ChainPureSource
namespace Q484.JointCrystal
open Q484.MovingCompare Q484.Smooth Q484.Arch Q484.Readout Q484.Crystal
open scoped Classical
set_option maxHeartbeats 960000

theorem curvePureHalfJet {K W I J₀ : Type} [Field K] [NumberField K] [DecidableEq I]
    {N d J m exponent c : ℕ} [NeZero N] {R : ℝ}
    {P J₁ A : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype J₁] [DecidableEq J₁] [AddCommGroup A] [Fintype A] [DecidableEq A]
    {N₁ g₀ cap q₀ : ℕ} {embed : (J₁ → A) ↪ (Fin d → ZMod N)} {recv : Finset (NumberField.FinitePlace K)}
    (h : Fin d ≃ Col I J₀) (mark : W → Unit) :
    let S := jetIndices d J
    let G := Multiplicative (Fin d → ZMod N)
    let Y := ↥S × G
    let idx : Y ≃ (Fin d → ZMod N) × ↥S := (Equiv.prodComm _ _).trans
      (Equiv.prodCongr Multiplicative.toAdd (Equiv.refl _))
    let src := curvePureSource (N := N) h
    ∀ (Z : W → Matrix Y Y K)
      (U : W → Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) K),
    Nonempty (CurveHalf P N₁ g₀ cap c q₀ embed recv m exponent R Z) →
    (∀ w, ∃ b, Z w = shiftedJet S idx 1 b) →
    (∀ w y x, (idx y).1 = (idx x).1 →
      Z w y x = U w (src (mark w) (idx y).1,(idx y).2) (src (mark w) (idx y).1,(idx x).2)) →
    let order := manyNodeJetOrder J (Multiplicative.toAdd : G ≃ _) Multiplicative.toAdd.bijective
    ∃ V : W → Matrix (JetIndex d J × G) (JetIndex d J × G) K,
      Nonempty (CurveHalf P N₁ g₀ cap c q₀ embed recv m exponent R V) ∧
      (∀ w, ∃ b, V w = shiftedJet S order 1 b) ∧
      (∀ w y x, (order y).1 = (order x).1 →
        V w y x = U w (src (mark w) (order y).1,(order y).2) (src (mark w) (order y).1,(order x).2)) := by
  intro S G Y idx src Z U input jet block order
  let e := fun x : JetIndex d J × G => ((globalJetOrder G d J x).2,x.2)
  refine ⟨fun w => (Z w).submatrix e e,curveHalfReindex Z input.some,?_,?_⟩
  · intro w
    obtain ⟨b,hb⟩ := jet w
    refine ⟨b,?_⟩
    change (Z w).submatrix e e = _
    rw [hb]
    rfl
  · exact fun w y x he => block w (e y) (e x) he

#print axioms curvePureHalfJet
end Q484.JointCrystal
