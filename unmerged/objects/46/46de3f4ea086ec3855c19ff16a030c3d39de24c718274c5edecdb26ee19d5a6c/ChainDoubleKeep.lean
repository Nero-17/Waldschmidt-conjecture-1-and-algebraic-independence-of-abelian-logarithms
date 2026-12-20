import Q484.JointCrystal.ManyNodeFrameDoubleValues
import Q484.HeightComplex.PoleMarks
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
theorem chainDoubleKeep [∀ i, Fintype (Lab i)]
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁)
    (hz₀ : φ₀ 0 = 0) (hz₁ : φ₁ 0 = 0) (neg : ∀ x, φ₁ (-x) = -φ₁ x)
    (charts : Idx → EllipticChart Lab) (A : FrameForms Lab n) (p : Fin n → ℂ)
    (u : ∀ i, ℂ →+ Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ))
    (zeroes : ∀ i z, (charts i).S z = 0 ↔ u i z = 0)
    (hq : ∀ i, u i (A.z i p) = complexPointEmbedding (doubleGridCurve W₀ W₁ i) F (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i))
    (hp : ∀ i j, u i ((charts i).q i j) = complexPointEmbedding (doubleGridCurve W₀ W₁ i) F (doubleGridP W₀ W₁ mark φ₁ i j))
    (periods : Idx → FW.Periods)
    (zeros : ∀ i z, (charts i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (away : ∀ i, ∀ t ∈ hpPoleMarks (charts i) i, ∀ k, A.z i p - t ≠ FW.period (periods i) k) :
    manyNodeDoubleGood base mark r z a b := by
  have ne (i : Idx) (t : ℂ) (ht : t ∈ hpPoleMarks (charts i) i) :
      u i (A.z i p) ≠ u i t := by
    intro he
    obtain ⟨k,hk⟩ := zeros i _ ((zeroes i (A.z i p-t)).mpr (by rw [map_sub, he, sub_self]))
    exact away i t ht k hk
  have nz (i : Idx) : doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i ≠ 0 := by
    intro he
    apply ne i 0 (hpPoleOrigin (charts i) i)
    rw [hq,he,map_zero,map_zero]
  refine ⟨?_,?_,?_⟩
  · intro i
    refine ⟨fun h => nz (.inl i) (by change φ₁ (base z i) = 0; rw [h,hz₁]),?_⟩
    intro j
    have eq := hq (.inl i)
    have ep := hp (.inl i) j
    change _ = complexPointEmbedding W₁ F (φ₁ (base z i)) at eq
    change _ = complexPointEmbedding W₁ F (φ₁ (mark i j)) at ep
    obtain ⟨l,r'⟩ := hpPoleSigns (charts (.inl i)) (.inl i) j
    constructor
    · intro h
      apply ne (.inl i) _ l
      rw [eq,ep,h]
    · intro h
      apply ne (.inl i) _ r'
      rw [eq,map_neg,ep,h,neg,map_neg]
  · exact fun j h => nz (.inr (false,j)) (by change φ₀ (a j) = 0; rw [h,hz₀])
  · exact fun j h => nz (.inr (true,j)) (by change φ₁ (b j) = 0; rw [h,hz₁])
#print axioms chainDoubleKeep
end
end Q484.JointCrystal
