import Q484.SingleCrystal.CurveFieldRoot
import Q484.HeightComplex.MarkedRootUnit

namespace Q484.JointCrystal
open Q484.Division Q484.Height

theorem chainRootFixedOfChar {F : Type} [Field F] [Algebra F ℂ]
    {N : ℕ} [NeZero N] (ζ : F) (hζ : ζ ^ N = 1)
    (eζ : algebraMap F ℂ ζ = ZMod.stdAddChar (1 : ZMod N)) :
    ∃ root : ZMod N ≃+ killedBy N (Additive Fˣ),
      algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N) := by
  obtain ⟨_,root,_,_,_,hr⟩ := markedRootUnit (algebraMap F ℂ) ζ eζ hζ
  exact ⟨root,hr⟩

theorem chainRootFixed {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    [IsGalois K L] [IsAlgClosed L] [CharZero L] [Algebra L ℂ]
    {G : Type} [AddCommGroup G] [DistribMulAction (L ≃ₐ[K] L) G]
    (M : IntermediateField K L) [Algebra M ℂ] (N : ℕ) [NeZero N] (Q : G)
    (h : M.fixingSubgroup ≤ divStabilizer K L N Q)
    (agree : ∀ z : M, algebraMap M ℂ z = algebraMap L ℂ z.val) :
    ∃ root : ZMod N ≃+ killedBy N (Additive Mˣ),
      algebraMap M ℂ ((root 1).val.toMul : M) = Complex.exp (2 * Real.pi * Complex.I / N) := by
  obtain ⟨ζ,hζ,eζ⟩ := curveFieldRoot M N Q h (algebraMap M ℂ).toRatAlgHom agree
  exact chainRootFixedOfChar ζ hζ eζ

#print axioms chainRootFixedOfChar
#print axioms chainRootFixed
end Q484.JointCrystal
