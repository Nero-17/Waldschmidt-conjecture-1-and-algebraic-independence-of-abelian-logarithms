import Q484.MixedSlots.ThreeShiftLedgerRetainedN7
import Q484.MixedSlots.ThreeShiftLedgerOffN7
import Q484.MixedSlots.ThreeShiftLedgerSubmatrixN7
namespace Q484.MixedSlots
open Q484.Mixed Q484.FourierCut Q484.Height Q484.JointCrystal
open Q484.Crystal Q484.ChartPhysical WeierstrassCurve.Affine Q484.Crystal.NeroFirstCopy
open scoped PeriodPair
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
theorem threeShiftLedgerPhysicalN7 {I J A : Type} [Fintype I] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    {K L M : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M] [Normal K L] [IsGalois M L] {N : ℕ} [NeZero N]
    {E₀ : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E₀ a) L)
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ γ : L ≃ₐ[K] L, (U (γ.restrictNormal M)).val =
        physical w first (fun a => (c a).finiteMatrix N (NeZero.ne N) γ) e) :
    let E := fun i : Label I J => E₀ (original w first i)
    let betti := fun i : Label I J => c (original w first i)
    let slot := threeGridSlotN6 e
    ∀ (coords : (Fin d → Fin N) → Label I J × Fin 3 → ℂ)
    (pp : Label I J → PeriodPair)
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
        ℘[pp i] (z (threeGridBettiSlotPointN7 betti t slot y i)), ℘'[pp i] (z (threeGridBettiSlotPointN7 betti t slot y i))] j),
    ∀ [Algebra K ℂ] (σ : M →ₐ[K] ℂ),
      (∀ a, σ a = algebraMap L ℂ (algebraMap M L a)) →
    ∃ values : A → Label I J × Fin 3 → M, ∃ seen : (Fin d → Fin N) → Label I J × Fin 3 → ℂ,
      (∀ x : Fin d → Fin N, (∀ i, (((x (slot i 0)).val : ZMod N), ((x (slot i 1)).val : ZMod N)) ≠ 0) → seen x = coords x) ∧
      (∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (values y i) = seen (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i) ∧
      (∀ (γ : M ≃ₐ[K] M) y i, γ (values y i) = values (threeGridAction t (U γ) y) i) ∧
      ∀ (x : Multiplicative (Fin d → ZMod N)) (kept : Finset (Multiplicative (Fin d → ZMod N))),
        (∀ r ∈ kept, ∀ i, threeGridBettiSlotPointN7 betti t slot (t (x*r)) i ≠ 0) →
        ∀ (φ : M →ₐ[K] ℂ) (γ : M ≃ₐ[K] M), (∀ z, σ (γ z) = φ z) →
        ∀ r ∈ kept, ∀ i, φ (values (t (x*r)) i) =
          coords (residuePoint ((U γ).val.mulVec (x.toAdd + r.toAdd))) i := by
  intro E betti slot coords pp sec model
  exact threeShiftLedgerRetainedN7 E betti t U slot
    (threeShiftLedgerSubmatrixN7 w first e c U hU)
    (threeShiftLedgerOffN7 w first e c U hU) coords pp sec model

#print axioms threeShiftLedgerPhysicalN7
end Q484.MixedSlots
