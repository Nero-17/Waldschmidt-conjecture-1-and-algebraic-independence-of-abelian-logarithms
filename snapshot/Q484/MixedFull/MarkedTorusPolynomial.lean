import Q484.MixedFull.TorusJetPolynomial

namespace Q484.Mixed
open MvPolynomial Q484.HeightGrid
open scoped Classical
noncomputable section

variable {T F : Type} [Fintype T] [Field F] {d : ℕ}

def markedTorusLinear (I : Type) (F : Type) [Field F] (a : T → ℤ) : MvPolynomial (I ⊕ T) F :=
  ∑ i, C (a i : F) * X (Sum.inr i)

def markedTorusPolynomial (I : Type) [Fintype I] (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ)
    (t : Fin d) (k : Fin d → ℕ) (cut : ℕ) : MvPolynomial (I ⊕ T) F :=
  if ∀ i, i ≠ t → k i = 0 then
    jetCut (characterLayer I j N ζ a) (cut - k t) *
      (markedTorusLinear I F a ^ k t * C (((k t).factorial : F)⁻¹))
  else 0

end
end Q484.Mixed
