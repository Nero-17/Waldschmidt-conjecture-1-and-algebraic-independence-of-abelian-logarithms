import Q484.JointCrystal.ManyNodeFrameDoubleGrid
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {I E A₀ A₁ F K : Type} {J : I → Type}
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ] {N n : ℕ} [NeZero N]
    [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Lab" => Labels J
theorem manyNodeDoublePhysical_values
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)

    (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁)
    (h₀ : ∀ x, x ≠ 0 → φ₀ x ≠ 0) (h₁ : ∀ x, x ≠ 0 → φ₁ x ≠ 0)
    (inj : Function.Injective φ₁) (neg : ∀ x, φ₁ (-x) = -φ₁ x)
    (hm : ∀ i j, mark i j ≠ 0)
    (h : manyNodeDoubleGood base mark r z a b)
    (charts : Idx → EllipticChart Lab) (A : FrameForms Lab n) (p : Fin n → ℂ)
    {f : Idx → ℂ → ℂ} (d : ∀ i, SlopeDisc (charts i).S (f i) (charts i).X (charts i).Y (charts i).ζ ⊤)
    (u : ∀ i, ℂ →+ Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ))
    (aff : ∀ i t, (charts i).S t ≠ 0 → ∃ he, u i t = Point.some ((charts i).X t) ((charts i).Y t/2) he)
    (zeroes : ∀ i z, (charts i).S z = 0 ↔ u i z = 0)
    (hx : A.x p = (r.val:ℂ)/N)
    (hq : ∀ i, u i (A.z i p) = complexPointEmbedding (doubleGridCurve W₀ W₁ i) F (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i))
    (hp : ∀ i j, u i ((charts i).q i j) = complexPointEmbedding (doubleGridCurve W₀ W₁ i) F (doubleGridP W₀ W₁ mark φ₁ i j))
    (hb : ∀ i, algebraMap F ℂ (vec r z a b i) = A.t i p - (charts i).ζ (A.z i p))
    (hs : ∀ i j, (charts i).s i j = -2 * (charts i).X ((charts i).q i j) / (charts i).Y ((charts i).q i j))
    (hc : ∀ i j, algebraMap F ℂ (tor r z a b i j) * sigmaInverse (charts i).S (A.z i p) ((charts i).q i j) =
        Complex.exp (A.γ i j p - A.t i p * (charts i).q i j)) :
    GridManyValues (algebraMap F ℂ)
      (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor r z a b) A charts p := by
  rw [manyNodeDoublePhysical_eq_gridManyPhysical]
  obtain ⟨good,marks,del⟩ := doubleGridGood W₀ W₁ base mark φ₀ φ₁ h₀ h₁ inj neg hm r z a b h
  exact gridManyPhysicalValues _ charts A p d u aff zeroes r.val N _ _ _ _ hx hq hp
    good marks del hb hs hc
#print axioms manyNodeDoublePhysical_values
end
end Q484.JointCrystal
