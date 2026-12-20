import Q484.MixedSlots.ThreeShiftLedgerBareN7
open Q484.CrystalFull Q484.Mixed Q484.FourierCut Q484.Height Q484.JointCrystal
namespace Q484.MixedSlots
open Q484.Crystal Q484.ChartPhysical WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem threeShiftLedgerSlotN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    {N : ℕ} [NeZero N] (E : ι → WeierstrassCurve.Affine K)
    [DecidableEq M] [Normal K M] [IsGalois M L]
    (betti : ∀ i, CurveBetti (E i) L)
    {d : ℕ} (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (slot : ι → Fin 2 ↪ Fin d)
    (hU : ∀ (g : L ≃ₐ[K] L) i, (U (g.restrictNormal M)).val.submatrix (slot i) (slot i) =
      (betti i).finiteMatrix N (NeZero.ne N) g)
    (off : ∀ γ i a j, j ∉ Set.range (slot i) → (U γ).val (slot i a) j = 0)
    (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (pp : ι → PeriodPair)
    (sec : ∀ i, ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w)
    (model : ∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
      (∀ c, algebraMap L ℂ (algebraMap M L (γ c)) = φ c) →
      ∀ y, (∀ i, threeGridBettiSlotPointN7 betti t slot y i ≠ 0) → ∀ i,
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
      v.val = N • z (threeGridBettiSlotPointN7 betti t slot y i) ∧
      ∀ j, coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z (threeGridBettiSlotPointN7 betti t slot y i)),
        ℘[pp i] (z (threeGridBettiSlotPointN7 betti t slot y i)), ℘'[pp i] (z (threeGridBettiSlotPointN7 betti t slot y i))] j) 
    [Algebra K ℂ] (σ : M →ₐ[K] ℂ)
    (hσ : ∀ a, σ a = algebraMap L ℂ (algebraMap M L a)) [Fintype ι] :
    ∃ values : A → ι × Fin 3 → M, ∃ seen : (Fin d → Fin N) → ι × Fin 3 → ℂ,
      (∀ x : Fin d → Fin N, (∀ i, (((x (slot i 0)).val : ZMod N), ((x (slot i 1)).val : ZMod N)) ≠ 0) → seen x = coords x) ∧
      (∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (values y i) = seen (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i) ∧
      (∀ (γ : M ≃ₐ[K] M) y i, γ (values y i) = values (threeGridAction t (U γ) y) i) ∧
    ∀ {F H Z : Type} [NormedField F] [CharZero F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedField H] [CharZero H] [IsUltrametricDist H] [CompleteSpace H] [IsAlgClosed H]
    [Algebra K H] [Algebra M H] [IsScalarTower K M H]
    (j : L →ₐ[K] H) (compat : ∀ x, j (algebraMap M L x) = algebraMap M H x)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (H₀ : ι → WeierstrassCurve (traceTransportBall F)) [∀ i, (H₀ i).IsElliptic]
    (inc : K →+* F)
    (close : ∀ i l, ‖inc (jetModelCoeffs (E i) l) - (jetModelCoeffs (H₀ i) l).val‖ < 1)
    (φ : F →+* H) (hφ : Isometry φ) (hOver : ∀ x, φ (inc x) = algebraMap K H x)
    [Field Z] [Algebra F Z] [IsAlgClosed Z] [Algebra Z ℂ]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (goodN : ¬ p ∣ N),
    ∃ (u : F) (δ : ι → Fin 5 → traceTransportBall F), ‖u‖ < 1 ∧
    ∀ y, (∀ i, threeGridBettiSlotPointN7 betti t slot y i ≠ 0) → ∀ i,
    let R := traceTransportBall H
    let J₀ := jetModelFive (markedBallMap φ hφ ∘ jetModelCoeffs (H₀ i)) (markedBallMap φ hφ ∘ δ i)
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₃
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.b₂
    ∃ (ev : PowerSeries R →+* H) (x y' b : PowerSeries R),
      ev PowerSeries.X = φ u ∧
      (∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s)) ∧
      ∀ l : Fin 3, algebraMap M H (values y (i,l)) =
        ev (jetLongNumerator a₁ a₃ b₂ x y' b (![2,0,1] l)) / 12 := by
  obtain ⟨values, seen, hc, read, equiv, _⟩ :=
    threeShiftLedgerBareN7 E betti t U slot hU off coords pp sec model σ hσ
  refine ⟨values, seen, hc, read, equiv, ?_⟩
  intro F H Z _ _ _ _ _ _ _ _ _ _ _ _ j compat p _ _ _ H₀ _ inc close φ hφ hOver _ _ _ _ lattice uniform goodN
  let good := fun y => ∀ i, threeGridBettiSlotPointN7 betti t slot y i ≠ 0
  have nz : ∀ y, good y → ∀ i,
      ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1)) ≠ (0 : ZMod N × ZMod N) := by
    intro y hy i h
    apply hy i
    unfold threeGridBettiSlotPointN7
    rw [h, map_zero]
    rfl
  exact threeGridTowerSlotN7 (Z:=Z) E betti good t U slot nz hU (fun x : Fin d → Fin N => ∀ i, (((x (slot i 0)).val : ZMod N), ((x (slot i 1)).val : ZMod N)) ≠ 0)
    (threeShiftLedgerPreserveN7 E betti t U slot off) coords pp model σ hσ
    values seen hc read sec j compat p H₀ inc close φ hφ hOver lattice uniform goodN

#print axioms threeShiftLedgerSlotN7
end Q484.MixedSlots

