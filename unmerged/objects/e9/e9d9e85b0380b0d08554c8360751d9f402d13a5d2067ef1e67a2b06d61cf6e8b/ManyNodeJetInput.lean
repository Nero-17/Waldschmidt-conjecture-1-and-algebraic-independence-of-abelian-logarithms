import Q484.SingleCrystal.ChainShiftInput
import Q484.JointCrystal.ManyNodeJetOrder
namespace Q484.JointCrystal
open Q484.MovingCompare Q484.Smooth Q484.Arch
open scoped Classical
noncomputable section
variable {K W I : Type} [Field K] [NumberField K] [AddCommGroup I] [Fintype I] [DecidableEq I]
    {m exponent c : ℕ} {R : ℝ}

theorem manyNodeSubtypeInput {D : Type} {p q : D → Prop}
    [f : Fintype (Subtype p)] [a : DecidableEq (Subtype p)]
    [g : Fintype (Subtype q)] [b : DecidableEq (Subtype q)]
    (h : ∀ x, p x ↔ q x)
    (Z : W → Matrix (Subtype p × Multiplicative I) (Subtype p × Multiplicative I) K)
    (u : CurveShiftInput m exponent c R Z) :
    let e := fun x : Subtype q × Multiplicative I => ((⟨x.1.val,(h _).mpr x.1.property⟩ : Subtype p), x.2)
    Nonempty (CurveShiftInput m exponent c R (fun w => (Z w).submatrix e e)) := by
  have he : p = q := funext fun x => propext (h x)
  subst q
  have h₁ : f = g := Subsingleton.elim _ _
  have h₂ : a = b := Subsingleton.elim _ _
  subst g
  subst b
  exact ⟨u⟩

theorem manyNodeJetInput {d J : ℕ}
    (Z : W → Matrix (↥(jetIndices d J) × Multiplicative I) (↥(jetIndices d J) × Multiplicative I) K)
    (u : CurveShiftInput m exponent c R Z) :
    let e := fun x : JetIndex d J × Multiplicative I =>
      ((globalJetOrder (Multiplicative I) d J x).2,x.2)
    Nonempty (CurveShiftInput m exponent c R (fun w => (Z w).submatrix e e)) :=
  manyNodeSubtypeInput (p:=fun x => x ∈ jetIndices d J) (q:=fun x => jetDegree x < J)
    (mem_jetIndices d J) Z u

#print axioms manyNodeJetInput
end
end Q484.JointCrystal
