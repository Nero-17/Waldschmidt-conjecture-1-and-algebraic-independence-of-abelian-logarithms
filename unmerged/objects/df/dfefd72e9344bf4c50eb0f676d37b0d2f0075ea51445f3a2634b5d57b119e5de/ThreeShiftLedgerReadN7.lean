import Q484.MixedSlots.ThreeGridTowerAllN7
import Q484.MixedSlots.ThreeGridMarkedTripleReadN7

namespace Q484.MixedSlots
open Q484.Height Q484.CrystalFull Q484.JointCrystal Q484.ChartPhysical Q484.Crystal Q484.Mixed Q484.FourierCut
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem threeShiftLedgerReadN7 {K M A ι : Type} [Field K] [Field M]
    [Algebra K M] [Algebra K ℂ] [DecidableEq M]
    {N d : ℕ} [NeZero N] (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (E : ι → WeierstrassCurve M)
    (P : A → ∀ i, (E i).toAffine.Point) (Q : ∀ i, (E i).toAffine.Point)
    (T : A → ι → Fin 3 → M) (B : ι → Fin 3 → M)
    (fixed : ∀ (γ : M ≃ₐ[K] M) i, γ (E i).a₁ = (E i).a₁ ∧
      γ (E i).a₃ = (E i).a₃ ∧ γ (E i).b₂ = (E i).b₂)
    (mark : ∀ (γ : M ≃ₐ[K] M) i j, γ (B i j) = B i j)
    (torsion : ∀ (γ : M ≃ₐ[K] M) y i j,
      γ (T y i j) = T (threeGridAction t (U γ) y) i j)
    (xy : ∀ (γ : M ≃ₐ[K] M) y i b,
      γ (affineCoords (E i).toAffine (P y i + Q i) b) =
        affineCoords (E i).toAffine (P (threeGridAction t (U γ) y) i + Q i) b)
    (σ : M →ₐ[K] ℂ) (c : (Fin d → Fin N) → ι × Fin 3 → ℂ) :
    let values := fun (y : A) (a : ι × Fin 3) =>
      threeGridMarkedValueN7 (E a.1) (P y a.1) (Q a.1) (T y a.1) (B a.1)
        ((![2,0,1] : Fin 3 → Fin 3) a.2)
    (∀ y a, σ (values y a) = c (residuePoint (t.symm y).toAdd) a) →
    ∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
      ∀ y a, φ (values y a) = c (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) a := by
  intro values table φ γ compat y a
  rw [← compat, ← table]
  apply congrArg σ
  rcases a with ⟨i,j⟩
  obtain ⟨h₁,h₃,h₂⟩ := fixed γ i
  fin_cases j <;>
    simp [values, threeGridMarkedValueN7, map_div₀, map_ofNat, xy γ, torsion γ, mark γ, h₁, h₃, h₂]

#print axioms threeShiftLedgerReadN7
end Q484.MixedSlots


