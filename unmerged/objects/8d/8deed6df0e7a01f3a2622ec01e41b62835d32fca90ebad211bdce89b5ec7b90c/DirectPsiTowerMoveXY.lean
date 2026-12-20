import Q484.HeightFull.GridModelMatch
import Q484.SignedFull.DirectPsiRawWindowHeight
namespace Q484.Signed.Direct
open Q484.Height Q484.Crystal Q484.HeightDisk Q484.Height.SigmaPeriods WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
variable {D K L : Type} [Field D] [Field K] [NumberField K] [DecidableEq K] [Algebra D K]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (C₀ : WeierstrassCurve.Affine D) [(C₀.baseChange K).IsElliptic]
    (M : WeierstrassCurve K) [M.IsElliptic] (g : K →+* L)
    (h1 : (C₀.baseChange K).a₁ = 0) (h2 : (C₀.baseChange K).a₂ = 0)
    (h3 : (C₀.baseChange K).a₃ = 0) (h4 : (C₀.baseChange K).a₄ = -M.c₄/48)
    (h6 : (C₀.baseChange K).a₆ = -M.c₆/864)
variable {I G A₀ A₁ : Type} [LinearOrder I] [AddCommGroup G] [AddCommGroup A₀] [AddCommGroup A₁]
    {N : ℕ} [NeZero N] (base : G → I → A₁) (φ : A₁ → Point (C₀.baseChange K))
    (vec : ZMod N → G → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → K)
    (r : ZMod N) (z : G) (a : Fin 2 → A₀) (b : Fin 2 → A₁)
    (hn : ∀ i, φ (base z i) ≠ 0)
include hn h1 h2 h3 h4 h6 in
theorem psiTowerMoveXY :
    let Y := fun i => jetPointMap M g
      ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm (φ (base z i)))
    let u := rawWindowMoving C₀ base φ vec r z a b
    (∀ i, g (u i 0) = affineCoords (M.map g).toAffine (Y i) false + (M.map g).b₂/12) ∧
    (∀ i, g (u i 1) = 2*affineCoords (M.map g).toAffine (Y i) true +
      (M.map g).a₁*affineCoords (M.map g).toAffine (Y i) false + (M.map g).a₃) := by
  intro Y u
  have hh (i : I) := gridModelMatch C₀ M g h1 h2 h3 h4 h6 _ (hn i) 0 (Y i) (by rw [sub_zero])
  constructor
  · intro i
    have h := (hh i).1
    rw [map_zero, zero_add] at h
    exact h
  · intro i
    have h := (hh i).2
    rw [map_zero, zero_add] at h
    exact h

include hn in
theorem psiTowerMoveXYOrbit {B H : Type} [AddCommGroup B] [AddCommGroup H]
    (P : B →+ (M.map g).toAffine.Point) (π : I → H →+ B) (w : H)
    (hpoint : ∀ i, P (π i w) = jetPointMap M g
      ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm (φ (base z i)))) :
    let u := rawWindowMoving C₀ base φ vec r z a b
    (∀ i, g (u i 0) = affineCoords (M.map g).toAffine (P (π i w)) false + (M.map g).b₂/12) ∧
    (∀ i, g (u i 1) = 2*affineCoords (M.map g).toAffine (P (π i w)) true +
      (M.map g).a₁*affineCoords (M.map g).toAffine (P (π i w)) false + (M.map g).a₃) := by
  intro u
  have hh := psiTowerMoveXY C₀ M g h1 h2 h3 h4 h6 base φ vec r z a b hn
  constructor
  · intro i
    rw [hpoint i]
    exact hh.1 i
  · intro i
    rw [hpoint i]
    exact hh.2 i

#print axioms psiTowerMoveXYOrbit
end Q484.Signed.Direct
