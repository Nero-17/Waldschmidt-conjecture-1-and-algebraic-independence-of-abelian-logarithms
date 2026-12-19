import Q484.JointCrystal.Entry75LiftMap
namespace Q484.JointCrystal

theorem entry75ShortCoordinates {F K : Type*} [Field F] [Field K]
    (σ : F →+* K) (W : WeierstrassCurve F) (E : WeierstrassCurve K)
    (href : W.map σ = E) :
    σ (W.b₂ / 12) = E.b₂ / 12 ∧
    ∀ x y : F, σ (x + W.b₂ / 12) = σ x + E.b₂ / 12 ∧
      σ (2*y + W.a₁*x + W.a₃) = 2*σ y + E.a₁*σ x + E.a₃ := by
  subst E
  have h : σ (W.b₂ / 12) = (W.map σ).b₂ / 12 := by
    rw [WeierstrassCurve.map_b₂, map_div₀, map_ofNat]
  refine ⟨h, fun x y => ⟨by rw [map_add,h], ?_⟩⟩
  rw [map_add, map_add, map_mul, map_ofNat, map_mul]
  <;> rfl

theorem entry75ReferenceDescent {M K : Type} [Field M] [Field K]
    [Algebra M K] [Algebra K ℂ] [Algebra M ℂ] [IsScalarTower M K ℂ]
    (E : WeierstrassCurve K)
    (model : ∃ W₀ : WeierstrassCurve M, W₀.IsElliptic ∧ W₀.map (algebraMap M K) = E) :
    ∃ W₀ : WeierstrassCurve.Affine M, W₀.IsElliptic ∧ W₀.map (algebraMap M K) = E ∧
      W₀.map (algebraMap M ℂ) = E.map (algebraMap K ℂ) ∧
      algebraMap M K (W₀.b₂ / 12) = E.b₂ / 12 ∧
      ∀ x y : M,
        algebraMap M ℂ (x + W₀.b₂ / 12) = algebraMap M ℂ x + (E.map (algebraMap K ℂ)).b₂ / 12 ∧
        algebraMap M ℂ (2*y + W₀.a₁*x + W₀.a₃) =
          2*algebraMap M ℂ y + (E.map (algebraMap K ℂ)).a₁*algebraMap M ℂ x +
            (E.map (algebraMap K ℂ)).a₃ := by
  obtain ⟨W,hW,href⟩ := model
  have hc : W.map (algebraMap M ℂ) = E.map (algebraMap K ℂ) := by
    rw [← href, WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq M K ℂ]
  exact ⟨W.toAffine,hW,href,hc,(entry75ShortCoordinates _ W E href).1,
    (entry75ShortCoordinates _ W _ hc).2⟩

#print axioms entry75ReferenceDescent
end Q484.JointCrystal
