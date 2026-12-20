import Q484.SignedFull.DirectPsiRawWindowHeight
import Q484.SignedFull.DirectPsiOrbitRecvFamily
import Q484.SignedFull.DirectPsiOrbitRecvUnit
import Q484.SignedFull.DirectPsiManyGeneratorPoint
import Q484.HeightFull.ChosenWindowPsiLabels
import Q484.JointCrystal.ManyNodeFrameDoublePhysical
import Q484.JointCrystal.ManyNodeFrameDouble
import Q484.SingleCrystal.ChainNodeBounds

namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
variable (W₀ W₁ : WeierstrassCurve.Affine K)
variable (base : E → I → A₁) (mark : ∀ i : I, upperMarks i → A₁)
variable (φ₀ : A₀ → WeierstrassCurve.Affine.Point (W₀.baseChange F))
variable (φ₁ : A₁ → WeierstrassCurve.Affine.Point (W₁.baseChange F))
variable (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
variable (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels (upperMarks (I:=I)) i → F)



open Q484.HeightDisk
variable {L : Type} [NormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
theorem rawWindowTorus_unit (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (σ : F →+* L) (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ)) (idx : PairIndex I → ZMod N)
    (g₂ : I → L) (y : I → Fin 3 → L) (S D : I → PowerSeries L)
    (q : I → L) (u V : PairIndex I → L)
    (hs : ∀ i, S i = scalarSeries (D i)) (hS : ∀ i, UnitBound ((p:ℝ)^3) (S i))
    (hg : ∀ i, ‖g₂ i / 2‖ ≤ ((p:ℝ)^3)^3)
    (bounds : ∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3)
    (hq : ∀ i, ‖q i‖ ≤ ((p:ℝ)^6)⁻¹) (hu : ∀ j, ‖u j‖ ≤ ((p:ℝ)^2)⁻¹)
    (hv : ∀ j, V j = hValue (initialH (D j.val.1) (y j.val.1 0) (y j.val.1 1)
      (y j.val.1 2) (g₂ j.val.1)) (q j.val.2))
    (htor : ∀ j, σ ((root (idx j)).val.toMul : F) * NormedSpace.exp (u j) * V j =
      σ (gridParameter W₁ (φ₁ (mark j.val.1 ⟨j.val.2,j.property⟩)) *
        tor r z a b (.inl j.val.1) ⟨j.val.2,j.property⟩)) :
    ∀ j s, ‖σ (rawWindowTorus W₁ mark φ₁ tor r z a b j s)‖ = 1 := by
  intro j s
  have ht : ((root (idx j)).val.toMul : F)^N = 1 := by
    rw [← Units.val_pow_eq_pow_val,show (root (idx j)).val.toMul^N = 1 from (root (idx j)).property]
    rfl
  let i := j.val.1
  obtain ⟨jet,ex,ey,eb⟩ := initial_spec (y i 0) (y i 1) (y i 2) (g₂ i)
  obtain ⟨hx,hy,hb⟩ := bounds i
  rw [← ex] at hx
  rw [← ey] at hy
  rw [← eb] at hb
  have hvec : y i = ![initialX (y i 0) (y i 1) (y i 2) (g₂ i) 0,
      initialY (y i 0) (y i 1) (y i 2) (g₂ i) 0,
      initialB (y i 0) (y i 1) (y i 2) (g₂ i) 0] := by
    rw [ex,ey,eb]
    funext l
    fin_cases l <;> rfl
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  unfold rawWindowTorus
  refine recv_torus_unit p σ _ _ (NeZero.ne N) ht (initialX (y i 0) (y i 1) (y i 2) (g₂ i)) (initialB (y i 0) (y i 1) (y i 2) (g₂ i) 0) (q j.val.2) (u j) (S i)
    (fun m => (jet.bound (one_le_pow₀ hp1) hx hy hb (hg i) m).1) hb (hS i) (hq j.val.2) (hu j) ?_ s
  rw [rankJetMatch jet (hs i) hvec]
  have he := htor j
  rw [hv] at he
  exact he
#print axioms rawWindowTorus_unit
end
end Q484.Signed.Direct


