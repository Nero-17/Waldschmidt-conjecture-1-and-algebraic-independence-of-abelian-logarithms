import Q484.SingleCrystal.ChainHalf
import Q484.JointCrystal.ManyNodeJetInput
import Q484.JointCrystal.ManyNodeActualError

namespace Q484.JointCrystal
open Q484.MovingCompare Q484.Smooth Q484.Arch Q484.Readout Q484.Crystal
open scoped Classical
set_option maxHeartbeats 960000

noncomputable section
variable {K W I : Type} [Field K] [NumberField K] [AddCommGroup I] [Fintype I] [DecidableEq I]
    {m exponent c : ℕ} {R : ℝ}
    {P J₁ A : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype J₁] [DecidableEq J₁] [AddCommGroup A] [Fintype A] [DecidableEq A]
    {N₁ g₀ cap q₀ : ℕ} {embed : (J₁ → A) ↪ I} {recv : Finset (NumberField.FinitePlace K)}

theorem curveHalfSubtype {D : Type} {p q : D → Prop}
    [f : Fintype (Subtype p)] [a : DecidableEq (Subtype p)]
    [g : Fintype (Subtype q)] [b : DecidableEq (Subtype q)]
    (h : ∀ x, p x ↔ q x)
    (Z : W → Matrix (Subtype p × Multiplicative I) (Subtype p × Multiplicative I) K)
    (u : CurveHalf P N₁ g₀ cap c q₀ embed recv m exponent R Z) :
    let e := fun x : Subtype q × Multiplicative I => ((⟨x.1.val,(h _).mpr x.1.property⟩ : Subtype p), x.2)
    Nonempty (CurveHalf P N₁ g₀ cap c q₀ embed recv m exponent R (fun w => (Z w).submatrix e e)) := by
  have he : p = q := funext fun x => propext (h x)
  subst q
  have h₁ : f = g := Subsingleton.elim _ _
  have h₂ : a = b := Subsingleton.elim _ _
  subst g
  subst b
  exact ⟨u⟩

theorem curveHalfReindex {d J : ℕ}
    (Z : W → Matrix (↥(jetIndices d J) × Multiplicative I) (↥(jetIndices d J) × Multiplicative I) K)
    (u : CurveHalf P N₁ g₀ cap c q₀ embed recv m exponent R Z) :
    let e := fun x : JetIndex d J × Multiplicative I =>
      ((globalJetOrder (Multiplicative I) d J x).2,x.2)
    Nonempty (CurveHalf P N₁ g₀ cap c q₀ embed recv m exponent R (fun w => (Z w).submatrix e e)) :=
  curveHalfSubtype (p:=fun x => x ∈ jetIndices d J) (q:=fun x => jetDegree x < J)
    (mem_jetIndices d J) Z u


end

theorem curveHalfJet {K W I J₀ : Type} [Field K] [NumberField K] [DecidableEq I]
    {N d J m exponent c : ℕ} [NeZero N] {R : ℝ}
    {P J₁ A : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype J₁] [DecidableEq J₁] [AddCommGroup A] [Fintype A] [DecidableEq A]
    {N₁ g₀ cap q₀ : ℕ} {embed : (J₁ → A) ↪ (Fin d → ZMod N)} {recv : Finset (NumberField.FinitePlace K)}
    (h : Fin d ≃ Col I J₀) (mark : W → I) :
    let S := jetIndices d J
    let G := Multiplicative (Fin d → ZMod N)
    let Y := ↥S × G
    let idx : Y ≃ (Fin d → ZMod N) × ↥S := (Equiv.prodComm _ _).trans
      (Equiv.prodCongr Multiplicative.toAdd (Equiv.refl _))
    let src := curveMarkedSource (N := N) h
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

#print axioms curveHalfJet
end Q484.JointCrystal
