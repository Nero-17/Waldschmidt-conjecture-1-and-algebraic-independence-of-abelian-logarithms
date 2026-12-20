import Q484.HeightFull.GridPhysicalValues
import Q484.HeightFull.GridBValue
namespace Q484.Height.MarkedProjection
open Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods
set_option maxHeartbeats 500000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K)
    {I : Type} {J : I → Type} {n : ℕ}
local notation "Pt" => Point (W.baseChange L)

theorem gridPeriodInitial (E : EllipticChart J) (A : FrameForms J n) (p : Fin n → ℂ)
    {f : ℂ → ℂ} (d : SlopeDisc E.S f E.X E.Y E.ζ ⊤)
    (u : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (aff : ∀ t, E.S t ≠ 0 → ∃ he, u t = Point.some (E.X t) (E.Y t/2) he)
    (zeroes : ∀ z, E.S z = 0 ↔ u z = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods E.S Λ quasi)
    (period : ∀ a, u (Λ a) = 0)
    (m N : ℕ) (Q : I → Pt) (P : ∀ i, J i → Pt) (B : I → L) (c : ∀ i, J i → L)
    (grid : GridValues (algebraMap L ℂ) (gridPhysical W m N Q P B c) A E p)
    (i : I) (a : ℤ × ℤ) :
    E.S (A.z i p + Λ a) ≠ 0 ∧
    algebraMap L ℂ (gridAffineX W (Q i)) = E.X (A.z i p + Λ a) ∧
    algebraMap L ℂ (gridAffineY W (Q i)) = E.Y (A.z i p + Λ a) ∧
    algebraMap L ℂ (B i) = A.t i p + quasi a - E.ζ (A.z i p + Λ a) := by
  have hz := grid.regular i
  have eq : u (A.z i p + Λ a) = u (A.z i p) := by rw [map_add,period,add_zero]
  have hn : E.S (A.z i p + Λ a) ≠ 0 := by rw [Ne,zeroes,eq,← zeroes]; exact hz
  obtain ⟨_,h₁⟩ := aff _ hz
  obtain ⟨_,h₂⟩ := aff _ hn
  obtain ⟨ex,ey⟩ := Point.some.inj (h₁.symm.trans (eq.symm.trans h₂))
  have et := h.zeta_translation a _ hz
  rw [(d.ds _ trivial hn).deriv,(d.ds _ trivial hz).deriv,
    mul_div_cancel_right₀ _ hn,mul_div_cancel_right₀ _ hz] at et
  refine ⟨hn,?_,?_,?_⟩
  · rw [← ex]; exact grid.wp i
  · rw [div_left_inj' (show (2:ℂ) ≠ 0 by norm_num)] at ey
    rw [← ey]; exact grid.wp' i
  · rw [et,add_sub_add_right_eq_sub]; exact grid.second i

#print axioms gridPeriodInitial
end Q484.Height.MarkedProjection


namespace Q484.Height
theorem periodGroupDescend {I : Type} (z t : I → ℂ) (Λ quasi : ℤ × ℤ →+ ℂ)
    (add : I → I → I → Prop) (neg : I → I → Prop)
    (ha : ∀ i j k : I × (ℤ × ℤ),
      z k.1 + Λ k.2 = z i.1 + Λ i.2 + (z j.1 + Λ j.2) →
      t k.1 + quasi k.2 = t i.1 + quasi i.2 + (t j.1 + quasi j.2) → add i.1 j.1 k.1)
    (hn : ∀ i j : I × (ℤ × ℤ),
      z j.1 + Λ j.2 = -(z i.1 + Λ i.2) →
      t j.1 + quasi j.2 = -(t i.1 + quasi i.2) → neg i.1 j.1) :
    (∀ i j k a, z k = z i + z j + Λ a → t k = t i + t j + quasi a → add i j k) ∧
    (∀ i j a, z j = -z i + Λ a → t j = -t i + quasi a → neg i j) := by
  constructor
  · intro i j k a hz ht
    apply ha (i,0) (j,0) (k,-a) <;> simp [hz,ht]
  · intro i j a hz ht
    apply hn (i,0) (j,-a) <;> simp [hz,ht]

#print axioms periodGroupDescend
end Q484.Height
