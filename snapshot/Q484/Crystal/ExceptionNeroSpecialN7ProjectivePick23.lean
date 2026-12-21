import Q484.Crystal.ExceptionNeroFirstSourceRat

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve
noncomputable section
variable {L : Type} [Field L]
set_option maxHeartbeats 2500000

def specialN7Cubic23 (W : WeierstrassCurve L) (x y z : L) : L :=
  y^2*z + W.a₁*x*y*z + W.a₃*y*z^2 -
    (x^3 + W.a₂*x^2*z + W.a₄*x*z^2 + W.a₆*z^3)

def specialN7ProjectX23 (v : VariableChange L) (x z : L) : L :=
  (↑(v.u⁻¹) : L)^2 * (x - v.r*z)

def specialN7ProjectY23 (v : VariableChange L) (x y z : L) : L :=
  (↑(v.u⁻¹) : L)^3 * (y - v.s*(x - v.r*z) - v.t*z)

theorem specialN7ProjectAffine23 (v : VariableChange L) (x y : L) :
    specialN7ProjectX23 v x 1 = traceChangeX v x ∧
    specialN7ProjectY23 v x y 1 = traceChangeY v x y := by
  simp only [specialN7ProjectX23, specialN7ProjectY23, traceChangeX, traceChangeY,
    mul_one, and_self]

theorem specialN7ProjectCubic23 (W : WeierstrassCurve L) (v : VariableChange L)
    (x y z : L) :
    specialN7Cubic23 (v • W) (specialN7ProjectX23 v x z)
      (specialN7ProjectY23 v x y z) z =
      (↑(v.u⁻¹) : L)^6 * specialN7Cubic23 W x y z := by
  simp only [specialN7Cubic23, specialN7ProjectX23, specialN7ProjectY23, variableChange_def]
  ring

theorem specialN7ProjectivePick23 {α : Type} [DecidableEq L] [IsAlgClosed L]
    [Infinite L] [CharP L 3]
    (spec : α → WeierstrassCurve L) [∀ i, (spec i).IsElliptic]
    (D : WeierstrassCurve L) [D.IsElliptic] (hd : D = ⟨0,0,0,-1,0⟩)
    (ss : ∀ i (P : (spec i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0) :
    ∃ (v : α → VariableChange L) (h : ∀ i, v i • spec i = D),
      (∀ i, (specialN7Pick spec D hd ss i).toAddMonoidHom =
        traceChangeTo (spec i) (v i) D (h i)) ∧
      ∀ i (x y z : L), specialN7Cubic23 D (specialN7ProjectX23 (v i) x z)
        (specialN7ProjectY23 (v i) x y z) z =
        (↑((v i).u⁻¹) : L)^6 * specialN7Cubic23 (spec i) x y z := by
  let f := specialN7Family spec D hd ss
  refine ⟨f.choose, f.choose_spec.choose, f.choose_spec.choose_spec.choose_spec.1, ?_⟩
  intro i x y z
  exact (congrArg (fun W => specialN7Cubic23 W (specialN7ProjectX23 (f.choose i) x z)
    (specialN7ProjectY23 (f.choose i) x y z) z) (f.choose_spec.choose i).symm).trans
      (specialN7ProjectCubic23 (spec i) (f.choose i) x y z)

#print axioms specialN7ProjectivePick23
end
end Q484.Crystal.NeroFirstCopy
