import Q484.JointCrystal.ManyPairGridAt
import Q484.JointCrystal.ManyNodeDecode
namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.Height.MarkedProjection Q484.Quant
attribute [local instance] weierstrassAction
noncomputable section
variable {ι K M G : Type} [Field K] [Field M] [Algebra K M] [DecidableEq M]
    {E : Option ι → WeierstrassCurve.Affine K} {N d : ℕ}
    (P : G → ManyNodePoints E M N) (B : G → Option ι × Fin 2 → M)

theorem manyPairGridAll [NumberField K] [NumberField M] [IsScalarTower ℚ K M]
    (τ : M →ₐ[ℚ] ℂ) (A : FrameForms (fun _ : Option ι × Fin 2 => Empty) d)
    (C : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (π : (M ≃ₐ[K] M) → Equiv.Perm G)
    (grid : G → Fin d → ℝ) 
    (hp : ∀ g y i j, P (π g y) i j = torsionTranslate N g (P y i j))
    (hb : ∀ g, ∀ y, manyPairValid P y → ∀ i, g (B y i) = B (π g y) i)
    (hv : ∀ y, manyPairValid P y → 
      GridManyValues τ.toRingHom (manyPairValues P B y) A C (fun j => (grid y j : ℂ))) :
    ∀ g, ∀ y, manyPairValid P y → 
      GridManyValues (orbitEmbedding τ g).toRingHom (manyPairValues P B y) A C
        (fun j => (grid (π g y) j : ℂ)) := by
  intro g y hy
  exact manyPairGrid P B τ A C (fun _ => True) π grid (Ω:=∅) (η:=0) hp
    (fun a _ => hb a) (fun z hz _ => hv z hz) g trivial y hy
    (by rw [mul_zero]; exact Metric.infDist_nonneg)

#print axioms manyPairGridAll
end
end Q484.JointCrystal
