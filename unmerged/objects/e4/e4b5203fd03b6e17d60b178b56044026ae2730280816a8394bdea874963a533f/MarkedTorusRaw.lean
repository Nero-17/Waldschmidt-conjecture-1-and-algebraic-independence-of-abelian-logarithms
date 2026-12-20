import Q484.MixedFull.MarkedTorusPolynomial
import Q484.MixedFull.JetConvolution
namespace Q484.Mixed
open MvPolynomial
open scoped Classical
variable {T F : Type} [Fintype T] [Field F] {d : ℕ}
noncomputable def correctedTorusJet (I : Type) [Fintype I] (j N : ℕ) (ζ : T → Fˣ)
    (a : T → ℤ) (t : Fin d) (W : Fin d → MvPolynomial (I ⊕ T) F) (cut : ℕ) :=
  jetConvolution (fun k => if k t ≤ cut then markedTorusPolynomial I j N ζ a t k cut else 0)
    (fun k => ∏ i, (W i ^ k i * C (((k i).factorial : F)⁻¹)))
end Q484.Mixed
