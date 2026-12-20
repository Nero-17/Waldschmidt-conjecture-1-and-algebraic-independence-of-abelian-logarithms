import Q484.MixedSlots.ThreeShiftLedgerReadN7
import Q484.MixedSlots.ThreeGridTorsionEval

namespace Q484.MixedSlots
open Q484.Height Q484.CrystalFull Q484.JointCrystal Q484.ChartPhysical Q484.Crystal Q484.Mixed Q484.FourierCut
open scoped Classical

open WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 2800000 in
theorem threeShiftLedgerReadXYN7 {K M A ι : Type} [Field K] [Field M]
    [Algebra K M] [Algebra M ℂ] [Algebra K ℂ] [DecidableEq M]
    {N d : ℕ} [NeZero N] (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (E : ι → WeierstrassCurve.Affine K)
    (P : A → ∀ i, Point ((E i).baseChange M)) (Q : ∀ i, Point ((E i).baseChange M))
    (T : A → ι → Fin 3 → M) (B : ι → Fin 3 → M)
    (mark : ∀ (γ : M ≃ₐ[K] M) i j, γ (B i j) = B i j)
    (torsion : ∀ (γ : M ≃ₐ[K] M) y i j,
      γ (T y i j) = T (threeGridAction t (U γ) y) i j)
    (move : ∀ (γ : M ≃ₐ[K] M) y i,
      γ • P y i = P (threeGridAction t (U γ) y) i)
    (base : ∀ (γ : M ≃ₐ[K] M) i, γ • Q i = Q i)
    (σ : M →ₐ[K] ℂ) (c : (Fin d → Fin N) → ι × Fin 3 → ℂ) :
    let values := fun (y : A) (a : ι × Fin 3) =>
      threeGridMarkedValueN7 ((E a.1).baseChange M) (P y a.1) (Q a.1) (T y a.1) (B a.1)
        ((![2,0,1] : Fin 3 → Fin 3) a.2)
    (∀ y a, σ (values y a) = c (residuePoint (t.symm y).toAdd) a) →
    ∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
      ∀ y a, φ (values y a) = c (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) a := by
  have fixed (γ : M ≃ₐ[K] M) (i : ι) :
      γ ((E i).baseChange M).a₁ = ((E i).baseChange M).a₁ ∧
      γ ((E i).baseChange M).a₃ = ((E i).baseChange M).a₃ ∧
      γ ((E i).baseChange M).b₂ = ((E i).baseChange M).b₂ := by
    refine ⟨γ.commutes (E i).a₁, γ.commutes (E i).a₃, ?_⟩
    change γ ((E i).map (algebraMap K M)).b₂ = ((E i).map (algebraMap K M)).b₂
    rw [WeierstrassCurve.map_b₂, γ.commutes]
  have xy (γ : M ≃ₐ[K] M) (y : A) (i : ι) (b : Bool) :
      γ (affineCoords _ (P y i + Q i) b) =
        affineCoords _ (P (threeGridAction t (U γ) y) i + Q i) b := by
    have act (R : Point ((E i).baseChange M)) :
        γ (affineCoords _ R b) = affineCoords _ (γ • R) b := by
      cases R with
      | zero => exact map_zero γ
      | some x z h => cases b <;> rfl
    rw [act, smul_add, move, base]
  exact threeShiftLedgerReadN7 t U (fun i => (E i).baseChange M)
    P Q T B fixed mark torsion xy σ c

theorem threeShiftLedgerMapAddN7 {K M : Type} [Field K] [Field M]
    [Algebra K M] [Algebra M ℂ] [DecidableEq M]
    (E : WeierstrassCurve.Affine K) (γ : M ≃ₐ[K] M)
    (P Q R : Point (E.baseChange M)) (move : γ • P = R) (base : γ • Q = Q) :
    threeGridTorsionMap E γ (P + Q) = complexPointEmbedding E M (R + Q) := by
  change complexPointEmbedding E M (γ • (P + Q)) = _
  rw [smul_add, move, base]

#print axioms threeShiftLedgerReadXYN7
#print axioms threeShiftLedgerMapAddN7
end Q484.MixedSlots
