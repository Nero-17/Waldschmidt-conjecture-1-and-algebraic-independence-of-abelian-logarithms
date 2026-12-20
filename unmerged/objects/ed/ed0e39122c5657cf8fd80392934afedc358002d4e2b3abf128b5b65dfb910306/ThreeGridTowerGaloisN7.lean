import Q484.MixedSlots.ThreeGridTowerSlotN7
import Q484.MixedSlots.ThreeGridGaloisLiftN7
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
theorem threeGridGaloisCoordsN7 {K L M : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K L]
    (φ : M →+* ℂ) (γ : M ≃ₐ[K] M)
    (h : ∀ c, algebraMap L ℂ (algebraMap M L (γ c)) = φ c) :
    ∃ g : L ≃ₐ[K] L, (∀ c, algebraMap L ℂ (g (algebraMap M L c)) = φ c) ∧
      ∀ (E : WeierstrassCurve.Affine K) (P : Point (E.baseChange L)) (b : Bool) (a : M),
      algebraMap M L a = affineCoords _ P b →
      φ a = affineCoords _ (threeGridTorsionMap E g P) b := by
  obtain ⟨g,hg⟩ := threeGridGaloisLiftN7 (L:=L) φ γ h
  refine ⟨g,hg,?_⟩
  intro E P b a ha
  rw [← hg a,ha]
  cases P with
  | zero =>
    change algebraMap L ℂ (g 0) = affineCoords _ (threeGridTorsionMap E g 0) b
    rw [map_zero,map_zero,map_zero]
    rfl
  | some x y hp => cases b <;> rfl

#print axioms threeGridGaloisCoordsN7

theorem threeGridTowerGaloisN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    {N : ℕ} [NeZero N] (E : ι → WeierstrassCurve.Affine K)
    [DecidableEq M] [Normal K M] [IsGalois M L] [Normal K L]
    (betti : ∀ i, CurveBetti (E i) L)
    (good : A → Prop)
    {d : ℕ} (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (slot : ι → Fin 2 ↪ Fin d)
    (nz : ∀ y, good y → ∀ i,
      ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1)) ≠ (0 : ZMod N × ZMod N))
    (hU : ∀ (g : L ≃ₐ[K] L) i, (U (g.restrictNormal M)).val.submatrix (slot i) (slot i) =
      (betti i).finiteMatrix N (NeZero.ne N) g)
    (regular : (Fin d → Fin N) → Prop)
    (preserve : ∀ γ : M ≃ₐ[K] M, ∀ y, good y ↔
      regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd))
    (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (pp : ι → PeriodPair)
    (model : ∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
      (∀ c, algebraMap L ℂ (algebraMap M L (γ c)) = φ c) →
      ∀ g : L ≃ₐ[K] L, (∀ c, algebraMap L ℂ (g (algebraMap M L c)) = φ c) →
      (∀ i (P : Point ((E i).baseChange L)) (b : Bool) (a : M),
        algebraMap M L a = affineCoords _ P b →
        φ a = affineCoords _ (threeGridTorsionMap (E i) g P) b) →
      ∀ y, good y → ∀ i,
      let W := ((E i).baseChange L).baseChange ℂ
      ∃ (z : Point ((E i).baseChange L) → ℂ)
        (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ u ∉ (pp i).lattice, ∀ v : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u+v.val) = tracePeriodZeta (pp i) u + η v) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → ℘[pp i] (z P) = affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.b₂/12 ∧
        ℘'[pp i] (z P) = 2*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) true +
          W.a₁*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.a₃) ∧
      v.val = N • z (((betti i).basis N (NeZero.ne N)).symm ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1))).val ∧
      ∀ j, coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z (((betti i).basis N (NeZero.ne N)).symm ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1))).val),
        ℘[pp i] (z (((betti i).basis N (NeZero.ne N)).symm ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1))).val), ℘'[pp i] (z (((betti i).basis N (NeZero.ne N)).symm ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1))).val)] j)
    [Algebra K ℂ] (σ : M →ₐ[K] ℂ)
    (hσ : ∀ a, σ a = algebraMap L ℂ (algebraMap M L a))
    (values : A → ι × Fin 3 → M) (c : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (hc : ∀ x, regular x → c x = coords x)
    (read : ∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (values y i) = c (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i)
    [Fintype ι]
    (sec : ∀ i, ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w)
    {F H Z : Type} [NormedField F] [CharZero F] [IsUltrametricDist F] [CompleteSpace F]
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
    (goodN : ¬ p ∣ N) :
    ∃ (u : F) (δ : ι → Fin 5 → traceTransportBall F), ‖u‖ < 1 ∧
    ∀ y, good y → ∀ i,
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
  refine threeGridTowerSlotN7 (Z:=Z) E betti good t U slot nz hU regular preserve coords pp
    ?_ σ hσ values c hc read sec j compat p H₀ inc close φ hφ hOver lattice uniform goodN
  intro ψ γ hψ
  obtain ⟨g,hg,hcoord⟩ := threeGridGaloisCoordsN7 (L:=L) ψ γ hψ
  intro y hy i
  obtain ⟨z,η,v,rest⟩ := model ψ γ hψ g hg (fun k => hcoord (E k)) y hy i
  exact ⟨g,z,η,v,hg,rest⟩

#print axioms threeGridTowerGaloisN7
end Q484.ChartPhysical
