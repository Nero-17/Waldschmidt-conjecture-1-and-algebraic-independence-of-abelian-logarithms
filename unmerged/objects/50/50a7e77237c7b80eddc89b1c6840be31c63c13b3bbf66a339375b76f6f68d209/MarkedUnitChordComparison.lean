import Q484.HeightFull.MarkedUnitOpenComparison
import Q484.HeightFull.SigmaChordFormula
import Q484.HeightFull.MarkedUnitSchemeCoverBridge
import Q484.HeightFull.MarkedUnitOpenHomExtend
import Q484.HeightFull.MarkedUnitOpenLiftLaw
import Q484.HeightFull.MarkedUnitOpenSectionLaw
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
variable {K F : Type} [Field K] [Field F]
    {B T U : Over (Spec (CommRingCat.of K))} [GrpObj B] [GrpObj T]
    [IsCommMonObj B] [IsCommMonObj T]
    {f : Spec (.of F) ⟶ Spec (.of K)}
local notation "H" => schemePoints B (Over.mk f)
local notation "V" => schemePoints T (Over.mk f)

open Q484.Height
theorem markedChordComparison [Algebra F ℂ] [Infinite H] {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (q : A) (φ : H →+ A) (π : T ⟶ B) (incl : U ⟶ B) [IsOpenImmersion incl.left]
    (s : U ⟶ T) (hs : s ≫ π = incl)
    (p : V →+ H) (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (κ : p.ker ≃+ Additive Fˣ) (bad : Set H) (finite : bad.Finite) (surj : Function.Surjective p)
    (cover : ∀ a, a ∉ bad → a.toMul.left (⊥ : PrimeSpectrum F) ∈ Set.range incl.left)

    {S R X Y ζ : ℂ → ℂ} (disc : Q484.HeightGrid.SlopeDisc S R X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (log : A → ℂ) (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    (nz : ∀ a, a ∉ bad → S (log (φ a)) ≠ 0 ∧ S (log (φ a) + log q) ≠ 0)
    (nq : S (log q) ≠ 0)
    (sum : ∀ a b, a+b ∉ bad → S (log (φ a)+log (φ b)) ≠ 0 ∧
      S (log (φ a)+log (φ b)+log q) ≠ 0)
    (law : ∀ a b, a ∉ bad → b ∉ bad → a+b ∉ bad →
      ∀ u v w : Over.mk f ⟶ U, u ≫ incl = a.toMul → v ≫ incl = b.toMul →
        w ≫ incl = (a+b).toMul →
        ∃ m : Additive Fˣ, (Additive.ofMul (u ≫ s) : V) + Additive.ofMul (v ≫ s) - Additive.ofMul (w ≫ s) = (κ.symm m).val ∧
          (algebraMap F ℂ (m.toMul : F))⁻¹ = -coverSlope X Y (log (φ a)) (log (φ b)) -
            coverSlope X Y (log (φ a)+log (φ b)) (log q)) :
    ∃ ψ : V →+ D.Point q, (∀ y, (ψ y).base = φ (p y)) ∧
      (∀ x : p.ker, ψ x.val = ⟨0,κ x⟩) ∧
      ∀ a ∉ bad, ∃ u : Over.mk f ⟶ U, u ≫ incl = a.toMul ∧
        ψ (Additive.ofMul (u ≫ s)) = D.zeroSection q (φ a) := by
  apply markedOpenComparison D q φ π incl s hs p hp κ bad finite surj cover
  intro a b ha hb hab u v w hu hv hw
  obtain ⟨m,he,hm⟩ := law a b ha hb hab u v w hu hv hw
  have eq : m = D.μ (φ a) (φ b) q := by
    apply Additive.toMul.injective
    apply Units.ext
    apply (algebraMap F ℂ).injective
    rw [realize]
    apply inv_injective
    exact hm.trans (sigmaMultiply_slopes disc simple _ _ _ (nz a ha).1 (nz b hb).1 nq
      (sum a b hab).1 (nz b hb).2 (nz a ha).2 (sum a b hab).2).symm
  rw [he,eq]

#print axioms markedChordComparison
end Q484.HeightFull
