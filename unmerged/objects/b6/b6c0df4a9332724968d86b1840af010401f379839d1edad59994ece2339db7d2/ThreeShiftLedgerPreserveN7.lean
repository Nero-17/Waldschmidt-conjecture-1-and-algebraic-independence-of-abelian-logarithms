import Q484.MixedSlots.ThreeGridBox
import Q484.MixedSlots.ThreeShiftLedgerOffN7

namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.JointCrystal Q484.Mixed
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000

private theorem ledgerPair {G ι : Type} [Group G] {d N : ℕ} [NeZero N]
    (U : G →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (slot : ι → Fin 2 ↪ Fin d)
    (off : ∀ γ i a j, j ∉ Set.range (slot i) → (U γ).val (slot i a) j = 0)
    (γ : G) (i : ι) (x : Fin d → ZMod N) :
    (x (slot i 0), x (slot i 1)) = 0 ↔
    ((U γ).val.mulVec x (slot i 0), (U γ).val.mulVec x (slot i 1)) = 0 := by
  have forward (γ : G) (i : ι) (x : Fin d → ZMod N)
      (hx : (x (slot i 0), x (slot i 1)) = 0) :
      ((U γ).val.mulVec x (slot i 0), (U γ).val.mulVec x (slot i 1)) = 0 := by
    have h : ∀ a, (U γ).val.mulVec x (slot i a) = 0 := by
      intro a
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ Set.range (slot i)
      · obtain ⟨b, rfl⟩ := hj
        have hz : x (slot i b) = 0 := by
          fin_cases b
          · exact congrArg Prod.fst hx
          · exact congrArg Prod.snd hx
        rw [hz, mul_zero]
      · change (U γ).val (slot i a) j * x j = 0
        rw [off γ i a j hj, zero_mul]
    exact Prod.ext (h 0) (h 1)
  refine ⟨forward γ i x, fun h => ?_⟩
  have hz := forward γ⁻¹ i ((U γ).val.mulVec x) h
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel,
      map_one, Units.val_one, Matrix.one_mulVec] at hz
  exact hz

theorem threeShiftLedgerPreserveN7 {K L M A ι : Type} [Field K] [Field L]
    [Algebra K L] [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M]
    {N d : ℕ} [NeZero N] (E : ι → WeierstrassCurve.Affine K)
    (betti : ∀ i, CurveBetti (E i) L)
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (slot : ι → Fin 2 ↪ Fin d)
    (off : ∀ γ i a j, j ∉ Set.range (slot i) → (U γ).val (slot i a) j = 0) :
    ∀ γ : M ≃ₐ[K] M, ∀ y : A,
      (∀ i, (((betti i).basis N (NeZero.ne N)).symm
        ((t.symm y).toAdd (slot i 0), (t.symm y).toAdd (slot i 1))).val ≠ 0) ↔
      (fun x : Fin d → Fin N => ∀ i,
        (((x (slot i 0)).val : ZMod N), ((x (slot i 1)).val : ZMod N)) ≠ 0)
        (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) := by
  intro γ y
  let x := (t.symm y).toAdd
  have he : (t.symm (threeGridAction t (U γ) y)).toAdd = (U γ).val.mulVec x := by
    change (t.symm (t (Multiplicative.ofAdd ((U γ).val.mulVec x)))).toAdd = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [he]
  apply forall_congr'
  intro i
  simp only [residuePoint, ZMod.natCast_zmod_val]
  apply not_congr
  refine Iff.trans ?_ (ledgerPair U slot off γ i x)
  let e := ((betti i).basis N (NeZero.ne N)).symm
  constructor
  · intro h
    exact e.injective ((show e (x (slot i 0), x (slot i 1)) = 0 from Subtype.ext h).trans (map_zero e).symm)
  · intro h
    change (e (x (slot i 0), x (slot i 1))).val = 0
    exact congrArg Subtype.val ((congrArg e h).trans (map_zero e))

#print axioms threeShiftLedgerPreserveN7

open Q484.Height Q484.Crystal.NeroFirstCopy
theorem threeShiftLedgerPhysicalPreserveN7 {I J A : Type} [Fintype I] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    {K L M : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M] [Normal K L] {N : ℕ} [NeZero N]
    {E : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E a) L)
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ γ : L ≃ₐ[K] L, (U (γ.restrictNormal M)).val =
        physical w first (fun a => (c a).finiteMatrix N (NeZero.ne N) γ) e) :
    let slot := threeGridSlotN6 e
    ∀ γ : M ≃ₐ[K] M, ∀ y : A,
      (∀ i, (((c (original w first i)).basis N (NeZero.ne N)).symm
        ((t.symm y).toAdd (slot i 0), (t.symm y).toAdd (slot i 1))).val ≠ 0) ↔
      (fun x : Fin d → Fin N => ∀ i,
        (((x (slot i 0)).val : ZMod N), ((x (slot i 1)).val : ZMod N)) ≠ 0)
        (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) :=
  threeShiftLedgerPreserveN7 (fun i => E (original w first i))
    (fun i => c (original w first i)) t U (threeGridSlotN6 e)
    (threeShiftLedgerOffN7 w first e c U hU)

#print axioms threeShiftLedgerPhysicalPreserveN7
end Q484.MixedSlots

