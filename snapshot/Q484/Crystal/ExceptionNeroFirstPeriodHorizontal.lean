import Mathlib

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology

theorem firstPeriodHorizontal {F : Type} [Field F]
    (σ : F →+* ℂ) (A : Matrix (Fin 2) (Fin 2) F)
    (f : ℂ × ℂ → ℂ × ℂ) (g : ℂ → ℂ)
    (D : ℂ × ℂ →L[ℂ] ℂ × ℂ) (d : ℂ →L[ℂ] ℂ)
    (hf : HasFDerivAt f D 0) (hg : HasFDerivAt g d 0)
    (row : ∀ z w : ℂ, (D (z,w)).1 = σ (A 0 0)*z + σ (A 0 1)*w)
    (comm : ∀ᶠ v : ℂ × ℂ in 𝓝 0, (f v).1 = g v.1) :
    σ (A 0 0) = d 1 ∧ A 0 1 = 0 := by
  let π := ContinuousLinearMap.fst ℂ ℂ ℂ
  have left := (π.hasFDerivAt (x := f 0)).comp (0 : ℂ × ℂ) hf
  have right := hg.comp (0 : ℂ × ℂ) (π.hasFDerivAt (x := 0))
  have eq : π.comp D = d.comp π :=
    left.unique (right.congr_of_eventuallyEq comm)
  have h (z w : ℂ) : (D (z,w)).1 = d z :=
    DFunLike.congr_fun eq (z,w)
  constructor
  · simpa [row] using h 1 0
  · apply σ.injective
    simpa [row] using h 0 1

#print axioms firstPeriodHorizontal
end Q484.Crystal.NeroFirstCopy
