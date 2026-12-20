import Q484.MixedSlots.ThreeShiftLedgerBareN7
import Q484.MixedSlots.ThreeShiftLedgerPreserveN7
import Q484.MixedSlots.ThreeGridTowerSlotN7
import Q484.MixedSlots.ThreeGridBetaChartN6
import Q484.MixedSlots.ThreeGridPadN6
open Q484.Mixed Q484.FourierCut Q484.Height Q484.JointCrystal
namespace Q484.MixedSlots
open Q484.Crystal Q484.ChartPhysical WeierstrassCurve.Affine
open scoped PeriodPair Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem threeShiftLedgerPatchedReadN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    {N : ℕ} [NeZero N] (E : ι → WeierstrassCurve.Affine K)
    [Normal K M] [IsGalois M L]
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
        ℘[pp i] (z (threeGridBettiSlotPointN7 betti t slot y i)), ℘'[pp i] (z (threeGridBettiSlotPointN7 betti t slot y i))] j) :
    ∀ [Algebra K ℂ] (σ : M →ₐ[K] ℂ),
      (∀ a, σ a = algebraMap L ℂ (algebraMap M L a)) →
    let regular := fun x : Fin d → Fin N => ∀ i,
      (((x (slot i 0)).val : ZMod N), ((x (slot i 1)).val : ZMod N)) ≠ 0
    let good := fun y : A => ∀ i, threeGridBettiSlotPointN7 betti t slot y i ≠ 0
    ∃ values : A → ι × Fin 3 → M, ∃ seen : (Fin d → Fin N) → ι × Fin 3 → ℂ,
      (∀ x, regular x → seen x = coords x) ∧
      (∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (values y i) = seen (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i) ∧
      (∀ (γ : M ≃ₐ[K] M) y i, γ (values y i) = values (threeGridAction t (U γ) y) i) ∧
      let patched := fun y : Multiplicative (Fin d → ZMod N) => if good (t y) then values (t y) else 0
      let c := fun x => if regular x then seen x else 0
      (∀ x, regular x → c x = coords x) ∧
      (∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (patched y i) = c (residuePoint ((U γ).val.mulVec y.toAdd)) i) ∧
      (∀ y, ¬ good (t y) → patched y = 0) ∧ (∀ x, ¬ regular x → c x = 0) := by
  intro _ σ hσ regular good
  obtain ⟨values,seen,hc,read,act,_⟩ :=
    threeShiftLedgerBareN7 E betti t U slot hU off coords pp sec model σ hσ
  refine ⟨values,seen,hc,read,act,?_⟩
  intro patched c
  refine ⟨fun x hx => by simp only [c,if_pos hx]; exact hc x hx, ?_, fun _ hy => if_neg hy,
    fun _ hx => if_neg hx⟩
  intro φ γ hφ y i
  have he : (t.symm (threeGridAction t (U γ) (t y))).toAdd = (U γ).val.mulVec y.toAdd := by
    change (t.symm (t (Multiplicative.ofAdd ((U γ).val.mulVec (t.symm (t y)).toAdd)))).toAdd = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  have hr : good (t y) ↔ regular (residuePoint ((U γ).val.mulVec y.toAdd)) := by
    rw [← he]
    exact threeShiftLedgerPreserveN7 E betti t U slot off γ (t y)
  by_cases hy : good (t y)
  · simp only [patched,c,if_pos hy,if_pos (hr.mp hy)]
    exact (read φ γ hφ (t y) i).trans (congrArg (fun z => seen (residuePoint z) i) he)
  · simp only [patched,c,if_neg hy,if_neg (mt hr.mpr hy),Pi.zero_apply,map_zero]

#print axioms threeShiftLedgerPatchedReadN7
end Q484.MixedSlots
