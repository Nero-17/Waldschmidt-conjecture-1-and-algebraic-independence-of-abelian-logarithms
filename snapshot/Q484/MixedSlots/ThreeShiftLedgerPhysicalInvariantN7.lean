import Q484.MixedSlots.ThreeGridZeroRegularN7
import Q484.MixedSlots.ThreeShiftLedgerInvariantN7
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.JointCrystal Q484.Mixed Q484.Height Q484.Crystal.NeroFirstCopy
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem threeShiftLedgerPhysicalInvariantN7 {I J A R : Type} [Fintype I] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    {K L M : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M] [Normal K L] [Algebra K ℂ] {N : ℕ} [NeZero N]
    {E : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E a) L)
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ γ : L ≃ₐ[K] L, (U (γ.restrictNormal M)).val =
        physical w first (fun a => (c a).finiteMatrix N (NeZero.ne N) γ) e)
    (σ : M →ₐ[K] ℂ) (values : A → R → M) (coords : (Fin d → Fin N) → R → ℂ) :
    let slot := threeGridSlotN6 e
    let good := fun y => ∀ i, (((c (original w first i)).basis N (NeZero.ne N)).symm
      ((t.symm y).toAdd (slot i 0), (t.symm y).toAdd (slot i 1))).val ≠ 0
    let regular := fun x : Fin d → Fin N => ∀ i,
      (((x (slot i 0)).val : ZMod N), ((x (slot i 1)).val : ZMod N)) ≠ 0
    (∀ γ y, good (threeGridAction t (U γ) y) ↔ good y) ∧
    ((∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
      ∀ y, good y → ∀ i, φ (values y i) =
        coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i) →
    let padded := fun y i => if good y then values y i else 0
    let seen := fun x i => if regular x then coords x i else 0
    (∀ x, regular x → seen x = coords x) ∧
    (∀ y, ¬ good y → padded y = 0) ∧
    (∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
      ∀ y i, φ (padded y i) = seen (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i) ∧
    (∀ γ : M ≃ₐ[K] M, ∀ y i, γ (padded y i) = padded (threeGridAction t (U γ) y) i)) := by
  intro slot good regular
  have preserve := threeShiftLedgerPhysicalPreserveN7 w first e c t U hU
  refine ⟨threeShiftLedgerInvariantN7 t U good regular preserve, ?_⟩
  intro read padded seen
  have hread : ∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
      ∀ y i, φ (padded y i) = seen (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i := by
    intro φ γ hγ y i
    by_cases hy : good y
    · have hr : regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) := (preserve γ y).mp hy
      simp only [padded, seen, hy, hr, ↓reduceIte]
      exact read φ γ hγ y hy i
    · have hr : ¬ regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) := mt (preserve γ y).mpr hy
      simp only [padded, seen, hy, hr, ↓reduceIte, map_zero]
  refine ⟨fun x hx => ?_, fun y hy => ?_, hread, ?_⟩
  · funext i
    simp only [seen, if_pos hx]
  · funext i
    simp only [padded, if_neg hy, Pi.zero_apply]
  intro γ y i
  apply σ.injective
  have hz := hread σ 1 (fun _ => rfl) (threeGridAction t (U γ) y) i
  have one (z : A) : threeGridAction t (U 1) z = z := by
    rw [map_one]
    change t (Multiplicative.ofAdd ((1 : Matrix (Fin d) (Fin d) (ZMod N)).mulVec
      (t.symm z).toAdd)) = z
    rw [Matrix.one_mulVec]
    exact t.apply_symm_apply z
  rw [one] at hz
  exact (hread (σ.comp γ.toAlgHom) γ (fun _ => rfl) y i).trans hz.symm

#print axioms threeShiftLedgerPhysicalInvariantN7
end Q484.MixedSlots
