import Q484.HeightFull.GridManyPhysicalValues
import Q484.JointCrystal.ManyNodeFrameDoublePhysical
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {I E A₀ A₁ F K : Type} {J : I → Type}
    [Field K] [Field F] [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Lab" => Labels J
variable (W₀ W₁ : WeierstrassCurve.Affine K)

def doubleGridCurve : Idx → WeierstrassCurve.Affine K
  | .inr (false,_) => W₀
  | .inr (true,_) => W₁
  | .inl _ => W₁

variable (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)

def doubleGridQ (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁) :
    ∀ i : Idx, Point ((doubleGridCurve W₀ W₁ i).baseChange F)
  | .inr (false,j) => φ₀ (a j)
  | .inr (true,j) => φ₁ (b j)
  | .inl i => φ₁ (base z i)

def doubleGridP : ∀ i : Idx, Lab i → Point ((doubleGridCurve W₀ W₁ i).baseChange F)
  | .inr _, j => Empty.elim j
  | .inl i, j => φ₁ (mark i j)

theorem manyNodeDoublePhysical_eq_gridManyPhysical
    (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁) :
    manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor r z a b =
      gridManyPhysical (doubleGridCurve W₀ W₁) r.val N (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b)
        (doubleGridP W₀ W₁ mark φ₁) (vec r z a b) (tor r z a b) := by
  unfold manyNodeDoublePhysical doubleGridJoin gridManyPhysical gridPhysical
  congr 1 <;> funext i <;> rcases i with i | ⟨_|_,j⟩ <;> first | rfl | (funext h; exact Empty.elim h)

#print axioms manyNodeDoublePhysical_eq_gridManyPhysical
end
end Q484.JointCrystal
