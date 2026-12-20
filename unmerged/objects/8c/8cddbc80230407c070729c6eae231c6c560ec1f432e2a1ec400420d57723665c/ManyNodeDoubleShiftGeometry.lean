import Q484.JointCrystal.ManyNodeDoubleRatio
import Q484.JointCrystal.ManyNodeFrameDouble
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.MovingCompare Q484.Local Q484.Crystal Q484.Upper
open WeierstrassCurve.Affine
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {I E A₀ A₁ F K : Type} {J : I → Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "Lab" => Labels J
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
variable (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)

def manyNodeDoubleSeparated (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)
    (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁) :
    (Unit × P Lab) ⊕ (Unit × P NoLabels) → F := by
  exact Sum.elim
    (MarkedProjection.ratio (MarkedProjection.point (Good (base z) mark ∧ ∀ j, b j ≠ 0)
      (gridPhysical (J:=Labels J) (L:=F) W₁ r.val N (fun i => φ₁ (combined (base z) (fun _ => b) i))
        (fun i j => φ₁ (marks mark i j)) (vec r z a b) (tor r z a b))))
    (MarkedProjection.ratio (MarkedProjection.point (∀ j, a j ≠ 0)
      (gridPhysical (J:=NoLabels) (L:=F) W₀ r.val N (fun i => φ₀ (a i))
        (fun _ j => Empty.elim j) (fun i => vec r z a b (.inr (false,i))) (fun _ j => Empty.elim j))))

#print axioms manyNodeDoubleSeparated
def manyNodeDoubleShiftGeometry {I E A₀ A₁ F K : Type} {J : I → Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
(W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)

    {c : ℕ} {R A B H : ℝ}
    (u : ChainShiftJetGeometry c R A B H
      (manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
        (manyNodeDoubleSeparated (K:=K) (F:=F) (N:=N) (J:=J) W₀ W₁ base mark φ₀ φ₁ vec tor))) :
    let keep := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (N:=N) (A₀:=A₀) base mark)
    let values := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (K:=K) (F:=F) (N:=N) (J:=J) W₀ W₁ base mark φ₀ φ₁ vec tor)
    ChainShiftJetGeometry c R A B H (fun y => MarkedProjection.ratio (K:=Labels J) (MarkedProjection.point (keep y) (values y))) := by
  intro keep values
  refine shiftGeometryRestrict _ ?_ u
  intro y j
  unfold keep values manyNodeDoubleRows manyNodeDoubleSeparated manyNodeDoublePhysical
  apply doubleGridJoin_ratio
  unfold manyNodeDoubleGood
  exact ⟨fun ⟨g,a,b⟩ => ⟨⟨g,b⟩,a⟩,fun ⟨⟨g,b⟩,a⟩ => ⟨g,a,b⟩⟩
#print axioms manyNodeDoubleShiftGeometry
end
end Q484.JointCrystal
