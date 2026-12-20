import Q484.HeightFull.SigmaDescent
import Q484.HeightFull.MarkedCurvePoints
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.HeightGrid
noncomputable section
set_option maxHeartbeats 1800000
variable {F B G : Type} [Field F] [CharZero F] [Algebra F ℂ]
  [AddCommGroup B] [AddCommGroup G] {S A X Y ζ : ℂ → ℂ}
  {Λ quasi : ℤ × ℤ →+ ℂ}
theorem chainSigmaCanonical (h : SigmaPeriods S Λ quasi)
    (disc : SlopeDisc S A X Y ζ ⊤) (iotaMap : B →+ G) (quotient : ℂ →+ G)
    (exactness : ∀ z, quotient z = 0 ↔ ∃ a, Λ a = z)
    (zeros : ∀ z, S z = 0 ↔ quotient z = 0)
    (log : B → ℂ) (law : ∀ a, quotient (log a) = iotaMap a)
    (g₂ : F) (x y : B → F)
    (hx : ∀ a z, quotient z = iotaMap a → a ≠ 0 → algebraMap F ℂ (x a) = X z)
    (hy : ∀ a z, quotient z = iotaMap a → a ≠ 0 → algebraMap F ℂ (y a) = Y z)
    (ode : ∀ z, S z ≠ 0 → deriv Y z = 6 * X z ^ 2 - algebraMap F ℂ g₂ / 2) :
    ∃ D : SigmaExtension B F, ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c) := by
  have coord (a : B) (z : ℂ) (ha : quotient z = iotaMap a) (hz : S z ≠ 0) :
      ∃ u v w : F, algebraMap F ℂ u = X z ∧ algebraMap F ℂ v = Y z ∧ algebraMap F ℂ w = deriv Y z := by
    have hn : a ≠ 0 := by
      rintro rfl
      exact hz ((zeros z).mpr (ha.trans (map_zero iotaMap)))
    refine ⟨x a,y a,6*x a ^ 2 - g₂/2,hx a z ha hn,hy a z ha hn,?_⟩
    rw [ode z hz,map_sub,map_mul,map_ofNat,map_pow,hx a z ha hn,map_div₀,map_ofNat]
  exact ⟨sigma_algebraic_extension h disc iotaMap quotient exactness zeros log law F coord,
    SigmaExtension.of_periods_value F S h iotaMap quotient exactness log law
      (sigma_multipliers h disc iotaMap quotient exactness zeros log law F coord)⟩

#print axioms chainSigmaCanonical
end
end Q484.JointCrystal
