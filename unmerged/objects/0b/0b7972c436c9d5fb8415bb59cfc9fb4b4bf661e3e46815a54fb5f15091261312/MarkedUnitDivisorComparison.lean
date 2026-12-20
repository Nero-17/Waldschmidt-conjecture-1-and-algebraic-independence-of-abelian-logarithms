import Q484.HeightFull.MarkedUnitRawChord
import Q484.HeightFull.MarkedUnitRawNormalized
import Q484.HeightFull.MarkedUnitChordComparison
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

open Q484.Height Q484.Height.MarkedUnit Filter Topology
theorem markedDivisorComparison [Algebra F ℂ] [Infinite H] {A : Type} [AddCommGroup A]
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
    {lattice quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S lattice quasi)
    (fund : ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + lattice a)
    (chart : ∀ b, b ∉ bad → ∃ n d : ℂ → ℂ,
      d 0 ≠ 0 ∧ DifferentiableAt ℂ d 0 ∧
      (∀ z a, n (z+lattice a) * d z = n z * d (z+lattice a)) ∧
      (∀ z a, d z ≠ 0 → d (z+lattice a) ≠ 0) ∧
      Dense {z | d z * sigmaRawNum S z (log (φ b)) (log q) ≠ 0} ∧
      (∀ z, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧ (z = 0 → g z = 1) ∧
        ∀ᶠ w in 𝓝 z, n w * sigmaRawDen S w (log (φ b)) (log q) =
          g w * (d w * sigmaRawNum S w (log (φ b)) (log q))) ∧
      ∀ a, a ∉ bad → a+b ∉ bad →
      ∀ u v w : Over.mk f ⟶ U, u ≫ incl = a.toMul → v ≫ incl = b.toMul →
        w ≫ incl = (a+b).toMul →
        ∃ m : Additive Fˣ, (Additive.ofMul (u ≫ s) : V) + Additive.ofMul (v ≫ s) - Additive.ofMul (w ≫ s) = (κ.symm m).val ∧
          algebraMap F ℂ (m.toMul : F) = n (log (φ a)) / d (log (φ a)) ∧ d (log (φ a)) ≠ 0) :
    ∃ ψ : V →+ D.Point q, (∀ y, (ψ y).base = φ (p y)) ∧
      (∀ x : p.ker, ψ x.val = ⟨0,κ x⟩) ∧
      ∀ a ∉ bad, ∃ u : Over.mk f ⟶ U, u ≫ incl = a.toMul ∧
        ψ (Additive.ofMul (u ≫ s)) = D.zeroSection q (φ a) := by
  apply markedChordComparison D q φ π incl s hs p hp κ bad finite surj cover disc simple log realize nz nq sum
  intro a b ha hb hab u v w hu hv hw
  obtain ⟨n,d,hd,diff,period,den,dense,loc,law⟩ := chart b hb
  obtain ⟨m,e,he,hd'⟩ := law a ha hab u v w hu hv hw
  refine ⟨m,e,?_⟩
  rw [he]
  exact rawChord disc simple _ _ _ (nz a ha).1 (nz b hb).1 nq (sum a b hab).1
    (nz b hb).2 (nz a ha).2 (sum a b hab).2 _ _ hd'
    (rawNormalized h fund _ _ n d (nz b hb).1 nq (nz b hb).2 hd diff period den dense loc _)

#print axioms markedDivisorComparison
end Q484.HeightFull

