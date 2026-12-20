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
theorem markedOpenComparison [Infinite H] {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (q : A) (φ : H →+ A) (π : T ⟶ B) (incl : U ⟶ B) [IsOpenImmersion incl.left]
    (s : U ⟶ T) (hs : s ≫ π = incl)
    (p : V →+ H) (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (κ : p.ker ≃+ Additive Fˣ) (bad : Set H) (finite : bad.Finite) (surj : Function.Surjective p)
    (cover : ∀ a, a ∉ bad → a.toMul.left (⊥ : PrimeSpectrum F) ∈ Set.range incl.left)

    (law : ∀ a b, a ∉ bad → b ∉ bad → a+b ∉ bad →
      ∀ u v w : Over.mk f ⟶ U, u ≫ incl = a.toMul → v ≫ incl = b.toMul →
        w ≫ incl = (a+b).toMul →
        (Additive.ofMul (u ≫ s) : V) + Additive.ofMul (v ≫ s) - Additive.ofMul (w ≫ s) = (κ.symm (D.μ (φ a) (φ b) q)).val) :
    ∃ ψ : V →+ D.Point q, (∀ y, (ψ y).base = φ (p y)) ∧
      (∀ x : p.ker, ψ x.val = ⟨0,κ x⟩) ∧
      ∀ a ∉ bad, ∃ u : Over.mk f ⟶ U, u ≫ incl = a.toMul ∧
        ψ (Additive.ofMul (u ≫ s)) = D.zeroSection q (φ a) := by
  obtain ⟨S,hS,chart,hμ⟩ := markedOpenSectionLaw π incl s hs p hp (fun a => a ∉ bad)
    surj cover (fun a b => (κ.symm (D.μ (φ a) (φ b) q)).val) law
  obtain ⟨ψ,good⟩ := MarkedUnit.openHomExtend p surj bad finite (D.openLift q p κ S hS φ)
    (fun x y hx hy hz => D.openLift_add q p κ S hS φ (fun a => a ∉ bad) hμ x y hx hy
      (by rw [map_add] at hz; exact hz))
  obtain ⟨proj,kernel,sec⟩ := D.openLiftFull q p κ S hS φ bad finite ψ good
  refine ⟨ψ,proj,kernel,?_⟩
  intro a ha
  obtain ⟨u,hu,he⟩ := chart a ha
  exact ⟨u,hu,by rw [he]; exact sec a ha⟩

#print axioms markedOpenComparison
end Q484.HeightFull
