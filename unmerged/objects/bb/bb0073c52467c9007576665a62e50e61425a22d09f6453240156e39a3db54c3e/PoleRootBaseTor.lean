import Q484.HeightComplex.PoleTorus
import Q484.HeightFull.MarkedUnitSectionLift
import Q484.HeightFull.SigmaExtensionFrame

namespace Q484.Height
open MarkedProjection
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
theorem hpRootBaseTor {I Z H A F C R : Type} {J : I → Type}
    [AddCommGroup H] [AddCommGroup A] [AddCommGroup C] [Field F] [Algebra F ℂ]
    {T : ∀ i, J i → Type} [∀ i j, AddCommGroup (T i j)]
    (πT : ∀ i j, T i j →+ H) (κ : ∀ i j, (πT i j).ker ≃+ Additive Fˣ)
    (S : ∀ i j, H → T i j) (hsT : ∀ i j b, πT i j (S i j b) = b)
    (lift : ∀ i j, Z → T i j) (mark : ∀ i, J i → H) (φ : H →+ A)
    (D : SigmaExtension A F)
    (hμ : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change πT i j _ = 0
      rw [map_sub,map_add,hsT,hsT,hsT,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i j)))
    (ι : A →+ C) (uni : ℂ →+ C) (σ : ℂ → ℂ) (log : A → ℂ)
    (law : ∀ a, uni (log a) = ι a)
    (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply σ (log a) (log b) (log c))
    {Λ quasi : ℤ × ℤ →+ ℂ} (sigma : SigmaPeriods σ Λ quasi)
    (exactness : ∀ z, uni z = 0 ↔ ∃ a, Λ a = z)
    (x : Z) (r : R) (Y : Bool → Fin 2 → H) (i : I) (j : J i) (z w : ℂ) :
    (D.coordinates ι uni σ log law realize sigma exactness).value (φ (mark i j))
      (D.sectionLift (φ (mark i j)) (πT i j) (κ i j) (S i j) (hsT i j) φ (hμ i j)
        (lift i j x)) z w =
      algebraMap F ℂ (hpMarkedTor πT κ S hsT lift r x Y (.inl i) j) * sigmaInverse σ z w := by
  rfl
#print axioms hpRootBaseTor
end Q484.Height
