import Q484.MixedSlots.ThreeGridPlaceCompleteN7
import Q484.CrystalFull.DescendThreeBettiN7
open Q484.Height Q484.CrystalFull
open Q484.Mixed Q484.FourierCut
namespace Q484.ChartPhysical
open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
open Q484.JointCrystal
open scoped Classical
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
theorem threeGridTowerCompleteN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    {N : ℕ} [NeZero N] (E : ι → WeierstrassCurve.Affine K)
    [DecidableEq M] [Normal K M] [IsGalois M L]
    (betti : ∀ i, CurveBetti (E i) L)
    (good : A → Prop) (T : ∀ y : A, ∀ i, Point ((E i).baseChange L))
    (ht : ∀ y, good y → ∀ i, N • T y i = 0)
    (nt : ∀ y, good y → ∀ i, T y i ≠ 0)
    {d : ℕ} (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (slot : ι → Fin 2 ↪ Fin d)
    (hU : ∀ (g : L ≃ₐ[K] L) i, (U (g.restrictNormal M)).val.submatrix (slot i) (slot i) =
      (betti i).finiteMatrix N (NeZero.ne N) g)
    (regular : (Fin d → Fin N) → Prop)
    (preserve : ∀ γ : M ≃ₐ[K] M, ∀ y, good y ↔
      regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd))
    (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (pp : ι → PeriodPair)
    (model : ∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
      (∀ c, algebraMap L ℂ (algebraMap M L (γ c)) = φ c) →
      ∀ y, good y → ∀ i,
      let W := ((E i).baseChange L).baseChange ℂ
      ∃ (g : L ≃ₐ[K] L) (z : Point ((E i).baseChange L) → ℂ)
        (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ c, algebraMap L ℂ (g (algebraMap M L c)) = φ c) ∧
      (∀ u ∉ (pp i).lattice, ∀ v : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u+v.val) = tracePeriodZeta (pp i) u + η v) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → ℘[pp i] (z P) = affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.b₂/12 ∧
        ℘'[pp i] (z P) = 2*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) true +
          W.a₁*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.a₃) ∧
      v.val = N • z (T y i) ∧
      ∀ j, coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z (T y i)),
        ℘[pp i] (z (T y i)), ℘'[pp i] (z (T y i))] j)
    [Algebra K ℂ] (σ : M →ₐ[K] ℂ)
    (hσ : ∀ a, σ a = algebraMap L ℂ (algebraMap M L a))
    (values : A → ι × Fin 3 → M) (c : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (hc : ∀ x, regular x → c x = coords x)
    (read : ∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (values y i) = c (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i)
    (y : A) (hy : good y) (i : ι)
    (sec : ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w)
    {F H Z : Type} [NormedField F] [CharZero F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedField H] [CharZero H] [IsUltrametricDist H] [CompleteSpace H] [IsAlgClosed H]
    [Algebra K H] [Algebra M H] [IsScalarTower K M H]
    (j : L →ₐ[K] H) (compat : ∀ x, j (algebraMap M L x) = algebraMap M H x)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (H₀ : WeierstrassCurve (traceTransportBall F)) [H₀.IsElliptic]
    (δ : Fin 5 → traceTransportBall F) (φ : F →+* H) (hφ : Isometry φ)
    [Field Z] [Algebra F Z] [IsAlgClosed Z] [Algebra Z ℂ]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (u : F) (hu : ‖u‖ < 1) (goodN : ¬ p ∣ N)
    (modelEq : (E i).baseChange H =
      (jetModelFive ((traceTransportBall F).subtype ∘ jetModelCoeffs H₀)
        ((traceTransportBall F).subtype ∘ δ)).map
          ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))) :
    let R := traceTransportBall H
    let J₀ := jetModelFive (markedBallMap φ hφ ∘ jetModelCoeffs H₀) (markedBallMap φ hφ ∘ δ)
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₃
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.b₂
    ∃ (ev : PowerSeries R →+* H) (x y' b : PowerSeries R),
      ev PowerSeries.X = φ u ∧
      (∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s)) ∧
      ∀ l : Fin 3, algebraMap M H (values y (i,l)) =
        ev (jetLongNumerator a₁ a₃ b₂ x y' b (![2,0,1] l)) / 12 := by
  obtain ⟨a,ha⟩ := threeGridDescentN6 betti slot U hU
  have card : Nat.card {P : Point ((E i).baseChange L) // N • P = 0} = N^2 := by
    change Nat.card (killedBy N (Point ((E i).baseChange L))) = N^2
    rw [Nat.card_congr ((betti i).basis N (NeZero.ne N)).toEquiv,Nat.card_prod,
      Nat.card_eq_fintype_card,ZMod.card,pow_two]
  exact threeGridPlaceCompleteN7 (Z:=Z) E a ha good T ht nt t U regular preserve coords pp model
    σ hσ values c hc read y hy i card sec j compat p H₀ δ φ hφ lattice uniform u hu goodN modelEq

#print axioms threeGridTowerCompleteN7
end Q484.ChartPhysical
