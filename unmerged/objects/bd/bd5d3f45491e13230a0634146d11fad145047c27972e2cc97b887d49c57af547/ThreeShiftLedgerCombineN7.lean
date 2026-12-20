import Q484.MixedSlots.ThreeShiftLedgerReadXYN7
import Q484.MixedSlots.ThreeShiftLedgerTReadN7
import Q484.MixedSlots.ThreeGridTorsionEval

namespace Q484.MixedSlots
open Q484.Height Q484.CrystalFull Q484.JointCrystal Q484.ChartPhysical Q484.Crystal Q484.Mixed Q484.FourierCut
open scoped Classical

open WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 2800000 in
theorem threeShiftLedgerCombineN7 {K M A ι : Type} [Field K] [Field M]
    [Algebra K M] [Algebra M ℂ] [Algebra K ℂ] [DecidableEq M]
    {N d : ℕ} [NeZero N] (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (E : ι → WeierstrassCurve.Affine K)
    (P : A → ∀ i, Point ((E i).baseChange M)) (Q : ∀ i, Point ((E i).baseChange M))
    (bare : A → ι × Fin 3 → M) (B : ι → Fin 3 → K)
    (σ : M →ₐ[K] ℂ) (tab : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (read : ∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (bare y i) = tab (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i)
    (move : ∀ (γ : M ≃ₐ[K] M) y i,
      γ • P y i = P (threeGridAction t (U γ) y) i)
    (base : ∀ (γ : M ≃ₐ[K] M) i, γ • Q i = Q i)
    (c : (Fin d → Fin N) → ι × Fin 3 → ℂ) :
    let values := fun (y : A) (a : ι × Fin 3) =>
      threeGridMarkedValueN7 ((E a.1).baseChange M) (P y a.1) (Q a.1) (fun j => bare y (a.1,j)) (fun j => algebraMap K M (B a.1 j))
        ((![2,0,1] : Fin 3 → Fin 3) a.2)
    (∀ y a, σ (values y a) = c (residuePoint (t.symm y).toAdd) a) →
    ∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
      ∀ y a, φ (values y a) = c (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) a := by
  exact threeShiftLedgerReadXYN7 t U E P Q (fun y i j => bare y (i,j))
    (fun i j => algebraMap K M (B i j)) (fun γ i j => γ.commutes (B i j))
    (threeShiftLedgerTReadN7 t U σ bare tab read) move base σ c

#print axioms threeShiftLedgerCombineN7
end Q484.MixedSlots
