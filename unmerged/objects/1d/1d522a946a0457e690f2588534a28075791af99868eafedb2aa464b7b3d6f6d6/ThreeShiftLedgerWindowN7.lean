import Q484.MixedSlots.ThreeShiftLedgerRetainedN7
import Q484.MixedSlots.ThreeShiftLedgerOrbitN7
import Q484.MixedSlots.ThreeShiftLedgerSamePointN7
import Q484.MixedSlots.ThreeShiftLedgerBareN7
import Q484.MixedSlots.ThreeShiftLedgerBetaN7
import Q484.MixedSlots.ThreeShiftLedgerPreserveN7
import Q484.MixedSlots.ThreeGridTowerSlotN7
import Q484.MixedSlots.ThreeGridBetaChartN6
import Q484.MixedSlots.ThreeGridPadN6
open Q484.Mixed Q484.FourierCut Q484.Height Q484.JointCrystal
namespace Q484.MixedSlots
open Q484.Crystal Q484.ChartPhysical WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
open Q484.Quant
attribute [local instance] jetAdditive
theorem threeShiftLedgerWindowN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    [NumberField K] [NumberField M] [IsScalarTower ℚ K M] {m k : ℕ} [NeZero (m^k)] (E : ι → WeierstrassCurve.Affine K)
    [Normal K M] [IsGalois M L]
    (betti : ∀ i, CurveBetti (E i) L)
    {d : ℕ} (t : Multiplicative (Fin d → ZMod (m^k)) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (slot : ι → Fin 2 ↪ Fin d)
    (hU : ∀ (g : L ≃ₐ[K] L) i, (U (g.restrictNormal M)).val.submatrix (slot i) (slot i) =
      (betti i).finiteMatrix (m^k) (NeZero.ne (m^k)) g)
    (off : ∀ γ i a j, j ∉ Set.range (slot i) → (U γ).val (slot i a) j = 0)
    (coords : (Fin d → Fin (m^k)) → ι × Fin 3 → ℂ)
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
      v.val = (m^k) • z (threeGridBettiSlotPointN7 betti t slot y i) ∧
      ∀ j, coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) (i,j) = ![η v / (m^k : ℕ) - tracePeriodZeta (pp i) (z (threeGridBettiSlotPointN7 betti t slot y i)),
        ℘[pp i] (z (threeGridBettiSlotPointN7 betti t slot y i)), ℘'[pp i] (z (threeGridBettiSlotPointN7 betti t slot y i))] j) :
    ∀ [Algebra K ℂ] (σ : M →ₐ[K] ℂ),
      (∀ a, σ a = algebraMap L ℂ (algebraMap M L a)) →
    ∃ values : A → ι × Fin 3 → M, ∃ seen : (Fin d → Fin (m^k)) → ι × Fin 3 → ℂ,
      (∀ x : Fin d → Fin (m^k), (∀ i, (((x (slot i 0)).val : ZMod (m^k)), ((x (slot i 1)).val : ZMod (m^k))) ≠ 0) → seen x = coords x) ∧
      (∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (values y i) = seen (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i) ∧
      (∀ (γ : M ≃ₐ[K] M) y i, γ (values y i) = values (threeGridAction t (U γ) y) i) ∧
      ∀ (σ₀ : M →ₐ[ℚ] ℂ), (∀ z, σ₀ z = σ z) →
      ∀ (x : Multiplicative (Fin d → ZMod (m^k))) (kept : Finset (Multiplicative (Fin d → ZMod (m^k)))),
      let T := fun (g : Multiplicative (Fin d → ZMod (m^k))) (i : ι) =>
        let z := threeShiftSlotProjN7 (m:=m) (k:=k) slot i g
        (((betti i).basis (m^k) (NeZero.ne _)).symm (z 0, z 1)).val
      (∀ r ∈ kept, ∀ i, T (x+r) i ≠ 0) →
      ∀ γ : M ≃ₐ[K] M, ∀ r ∈ kept, ∀ i,
        (orbitEmbedding σ₀ γ).toRingHom (values (t (x*r)) i) =
          coords (residuePoint ((U γ).val.mulVec (x.toAdd + r.toAdd))) i := by
  intro _ σ hσ
  obtain ⟨values,seen,hc,read,equiv,retained⟩ :=
    threeShiftLedgerRetainedN7 E betti t U slot hU off coords pp sec model σ hσ
  refine ⟨values,seen,hc,read,equiv,?_⟩
  intro σ₀ same x kept T h
  exact threeShiftLedgerOrbitN7 σ σ₀ same t U values coords x kept
    (retained x kept (threeShiftLedgerSameKeptN7 (m:=m) (k:=k) betti t slot x kept h))

#print axioms threeShiftLedgerWindowN7
end Q484.MixedSlots

