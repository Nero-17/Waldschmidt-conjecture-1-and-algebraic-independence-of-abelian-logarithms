import Q484.HeightComplex.PointManyGrid
import Q484.HeightComplex.MarkedPhysicalGalois
import Q484.Quant.Galois
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.Quant
variable {I L F G : Type} {K : I → Type}
    [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    {d : ℕ}

theorem pureFrameOrbit (τ : F →ₐ[ℚ] ℂ) (A : FrameForms K d) (E : I → EllipticChart K)
    (event : (F ≃ₐ[L] F) → Prop) (π : (F ≃ₐ[L] F) → Equiv.Perm G)
    (grid : G → Fin d → ℝ) (ok : G → Prop) (V : G → Values (F:=F) K)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hv : ∀ y, ok y → 3 * η ≤ Metric.infDist (grid y) Ωᶜ →
      GridManyValues τ.toRingHom (V y) A E (fun j => (grid y j : ℂ)))
    (hk : ∀ g, event g → ∀ y, ok y → ok (π g y))
    (ht : ∀ g, event g → ∀ y, ok y → transport g (V y) = V (π g y)) :
    ∀ g, event g → ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π g y)) Ωᶜ →
      GridManyValues (orbitEmbedding τ g).toRingHom (V y) A E (fun j => (grid (π g y) j : ℂ)) := by
  intro g he y hy hd
  have h := hv (π g y) (hk g he y hy) hd
  rw [← ht g he y hy] at h
  exact ⟨h.scalar,h.second,h.wp,h.wp',h.mark,h.torus,h.regular,h.plus,h.separated⟩

#print axioms pureFrameOrbit
end Q484.JointCrystal
