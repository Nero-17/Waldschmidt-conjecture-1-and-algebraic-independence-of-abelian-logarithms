import Q484.HeightFull.GridDividedValues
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

theorem gridOrbitValues (E : EllipticChart J) (A : FrameForms J n) (p : Fin n → ℂ)
    {f : ℂ → ℂ} (d : SlopeDisc E.S f E.X E.Y E.ζ ⊤)
    (u : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (aff : ∀ t, E.S t ≠ 0 → ∃ he, u t = Point.some (E.X t) (E.Y t/2) he)
    (zeroes : ∀ z, E.S z = 0 ↔ u z = 0)
    (m N : ℕ) (Q : I → Pt) (P : ∀ i, J i → Pt)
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
    (D : SigmaExtension (Point (W.baseChange L)) L)
    (log : Pt → ℂ) (law : ∀ a, u (log a) = complexPointEmbedding W L a)
    (realize : ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
      sigmaMultiply E.S (log a) (log b) (log c))
    (x x₀ : ∀ i j, D.Point (P i j)) (w y v : ∀ i, J i → ℂ)
    (hw : ∀ i j, E.q i j = N • w i j)
    (hg : ∀ i j, A.γ i j p = k i * v i j + y i j)
    (hb : ∀ i j, (D.coordinates (complexPointEmbedding W L) u E.S log law realize h exactness).value
        (P i j) (x₀ i j) (q i / N) (E.q i j) = Complex.exp (v i j - r i / N * E.q i j))
    (ho : ∀ i j, let V := D.coordinates (complexPointEmbedding W L) u E.S log law realize h exactness
      V.value (P i j) (x i j) (A.z i p) (E.q i j) =
        V.value (P i j) (x₀ i j) (q i / N) (E.q i j) ^ k i *
          Complex.exp (-(quasi (a i) * w i j) + y i j)) :
    ∃ B : I → L, GridValues (algebraMap L ℂ)
      (gridPhysical W m N Q P B (fun i j => ((x i j).value.toMul : L))) A E p := by
  letI : NeZero N := ⟨hN.ne'⟩
  refine gridDividedValues W E A p d u aff zeroes m N Q P _ hx hq hp good marks del
    h₁ h₂ h₃ h exactness inj hN R q r b k a eqR nz base ez et hs ?_
  intro i j
  have ht : A.t i p = k i * (r i / N) + quasi (a i) / N := by
    rw [← mul_div_assoc,← add_div,← et i,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  exact gridOrbitExponential (hw i j) ht (hg i j) (hb i j) (ho i j)

#print axioms gridOrbitValues
end
end Q484.Height.MarkedProjection
