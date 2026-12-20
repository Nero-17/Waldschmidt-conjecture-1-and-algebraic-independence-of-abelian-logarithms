import Q484.CrystalFull.ResiduePoint
import Q484.CrystalFull.LiftRationalDefinition
import Q484.CrystalFull.LiftSchemeFamily

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve Polynomial

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [DecidableEq ℂ]

theorem deuring72_complex_action (g : L ≃+* ℂ) (F : WeierstrassCurve L) [F.IsElliptic]
    (γ : AddMonoid.End F.toAffine.Point) (rat : TraceRationalMap γ)
    (ns : ∀ m : ℤ, γ ≠ (m : AddMonoid.End F.toAffine.Point)) :
    ∃ a : AddMonoid.End (F.map g.toRingHom).toAffine.Point,
      TraceRationalMap a ∧ ∀ m : ℤ, a ≠ (m : AddMonoid.End (F.map g.toRingHom).toAffine.Point) := by
  have nz : γ ≠ 0 := by simpa only [Int.cast_zero] using ns 0
  obtain ⟨T,hT⟩ := graph_of_nonzero_rational F γ rat nz
  obtain ⟨a,ha,hns⟩ := represents_conjugate_nonscalar g F T γ hT (nonscalar_pointwise γ ns)
  refine ⟨a,rational_of_graph _ a _ ha,?_⟩
  intro m hm
  obtain ⟨x,hx⟩ := hns m
  apply hx
  rw [hm,AddMonoid.End.intCast_apply]

theorem deuring72_complex (g : L ≃+* ℂ) (F : WeierstrassCurve L) [F.IsElliptic]
    (γ : AddMonoid.End F.toAffine.Point) (rat : TraceRationalMap γ)
    (ns : ∀ m : ℤ, γ ≠ (m : AddMonoid.End F.toAffine.Point))
    (cm : ∀ (E : WeierstrassCurve ℂ) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point),
      TraceRationalMap a → (∀ m : ℤ, a ≠ (m : AddMonoid.End E.toAffine.Point)) →
        IsAlgebraic ℚ E.j) :
    IsAlgebraic ℚ F.j := by
  obtain ⟨a,ha,hns⟩ := deuring72_complex_action g F γ rat ns
  have h := cm (F.map g.toRingHom) a ha hns
  rw [map_j] at h
  let φ : L →ₐ[ℚ] ℂ := { g.toRingHom with commutes' := fun r => map_ratCast g r }
  obtain ⟨P,hP,hz⟩ := h
  change aeval (φ F.j) P = 0 at hz
  rw [aeval_algHom_apply] at hz
  exact ⟨P,hP,φ.injective (hz.trans (map_zero φ).symm)⟩

end Q484.CrystalFull

