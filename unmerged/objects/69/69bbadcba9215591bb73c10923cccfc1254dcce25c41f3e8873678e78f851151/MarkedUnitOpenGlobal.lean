import Q484.HeightFull.MarkedUnitExtendSection
import Q484.HeightFull.MarkedUnitOpenComparison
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
theorem markedOpenGlobal {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (q : A) (φ : H →+ A) (π : T ⟶ B) (incl : U ⟶ B) [IsOpenImmersion incl.left]
    (s : U ⟶ T) (hs : s ≫ π = incl)
    (p : V →+ H) (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (κ : p.ker ≃+ Additive Fˣ) (mark : H) (surj : Function.Surjective p)
    (ψ : V →+ D.Point q) (proj : ∀ y, (ψ y).base = φ (p y))
    (kernel : ∀ x : p.ker, ψ x.val = ⟨0,κ x⟩)
    (good : ∀ a ∉ ({0,mark,-mark} : Set H), ∃ u : Over.mk f ⟶ U, u ≫ incl = a.toMul ∧
        ψ (Additive.ofMul (u ≫ s)) = D.zeroSection q (φ a)) :
    ∃ (S : H → V) (hsT : ∀ a, p (S a) = a)
      (hμ : ∀ a b, κ ⟨S a + S b - S (a+b), by
        change p _ = 0; rw [map_sub,map_add,hsT,hsT,hsT,sub_self]⟩ = D.μ (φ a) (φ b) q),
      D.sectionLift q p κ S hsT φ hμ = ψ ∧
      ∀ b, b ≠ 0 → b ≠ mark → b ≠ -mark →
        ∃ u : Over.mk f ⟶ U, u ≫ incl = b.toMul ∧ u ≫ s = (S b).toMul := by
  obtain ⟨S,hsT,hμ,e,unique⟩ := D.extendSection q p κ φ ψ proj kernel surj
  refine ⟨S,hsT,hμ,e,?_⟩
  intro b h₀ h₁ h₂
  obtain ⟨u,hu,hv⟩ := good b (by simp [h₀,h₁,h₂])
  have eq : p (Additive.ofMul (u ≫ s)) = b := by
    apply Additive.toMul.injective
    rw [hp]
    change (u ≫ s) ≫ π = b.toMul
    rw [Category.assoc,hs,hu]
  exact ⟨u,hu,congrArg Additive.toMul (unique b _ eq hv).symm⟩

#print axioms markedOpenGlobal
end Q484.HeightFull
