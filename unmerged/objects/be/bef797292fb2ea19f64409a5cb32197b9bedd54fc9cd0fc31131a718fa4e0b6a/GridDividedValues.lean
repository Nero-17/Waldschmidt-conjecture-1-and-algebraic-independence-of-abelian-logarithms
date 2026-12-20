import Q484.HeightFull.GridPhysicalValues
import Q484.HeightFull.GridBValue

namespace Q484.Height.MarkedProjection
open Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K)
    {I : Type} {J : I → Type} {n : ℕ}
local notation "Pt" => Point (W.baseChange L)

theorem gridDividedValues (E : EllipticChart J) (A : FrameForms J n) (p : Fin n → ℂ)
    {f : ℂ → ℂ} (d : SlopeDisc E.S f E.X E.Y E.ζ ⊤)
    (u : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (aff : ∀ t, E.S t ≠ 0 → ∃ he, u t = Point.some (E.X t) (E.Y t/2) he)
    (zeroes : ∀ z, E.S z = 0 ↔ u z = 0)
    (m N : ℕ) (Q : I → Pt) (P : ∀ i, J i → Pt) (c : ∀ i, J i → L)
    (hx : A.x p = (m:ℂ)/N)
    (hq : ∀ i, u (A.z i p) = complexPointEmbedding W L (Q i))
    (hp : ∀ i j, u (E.q i j) = complexPointEmbedding W L (P i j))
    (good : ∀ i, Q i ≠ 0) (marks : ∀ i j, P i j ≠ 0)
    (del : ∀ i j, Q i ≠ P i j ∧ Q i ≠ -P i j)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods E.S Λ quasi)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z) (inj : Function.Injective Λ)
    (hN : 0 < N) (R : I → Pt) (q r : I → ℂ) (b : I → L)
    (k : I → ℕ) (a : I → ℤ × ℤ)
    (eqR : ∀ i, u (q i) = complexPointEmbedding W L (R i))
    (nz : ∀ i, E.S (q i) ≠ 0)
    (base : ∀ i, algebraMap L ℂ (b i) = r i - E.ζ (q i))
    (ez : ∀ i, (N:ℂ)*A.z i p = k i*q i + Λ (a i))
    (et : ∀ i, (N:ℂ)*A.t i p = k i*r i + quasi (a i))
    (hs : ∀ i j, E.s i j = -2 * E.X (E.q i j) / E.Y (E.q i j))
    (hc : ∀ i j, algebraMap L ℂ (c i j) * sigmaInverse E.S (A.z i p) (E.q i j) =
        Complex.exp (A.γ i j p - A.t i p * E.q i j)) :
    ∃ B : I → L, GridValues (algebraMap L ℂ) (gridPhysical W m N Q P B c) A E p := by
  have hb (i : I) := gridBValue W h₁ h₂ h₃ h d u aff exactness zeroes inj
    (Q i) (R i) (A.z i p) (A.t i p) (q i) (r i) N (k i) (a i) (b i) hN
    (hq i) (eqR i) (gridAffineXY W u aff zeroes (Q i) _ (hq i) (good i)).1
    (nz i) (base i) (ez i) (et i)
  choose B hB using hb
  exact ⟨B,gridPhysicalValues W E A p d u aff zeroes m N Q P B c hx hq hp good marks del hB hs hc⟩

#print axioms gridDividedValues
end
end Q484.Height.MarkedProjection
