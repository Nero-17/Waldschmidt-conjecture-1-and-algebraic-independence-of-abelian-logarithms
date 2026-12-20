import Q484.SingleCrystal.StreamDirectionGrid
import Q484.JointCrystal.ManyDirectionFixedAnchor
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
variable {K S I J : Type} [Field K] [NumberField K] {d D M : ℕ}
    [Fintype S] [DecidableEq S] (h : Fin d ≃ Letter S)
    (lift : S × Fin 5 → MarkParam I J) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (a : ManyNode S D) (b : ManyNode S M)

theorem streamDirectionGrid_anchor (ha : manyNodeNat a = manyNodeNat b) :
    streamDirectionGrid h lift r p a K = streamDirectionGrid h lift r p b K := by
  unfold streamDirectionGrid manyDirectionNodeCompose
  rw [manyNodeDirection_anchor p a b ha]

theorem streamDirectionGrid_uniform (F : Type) [Field F] [NumberField F]
    (ha : manyNodeNat a = manyNodeNat b) :
    (streamDirectionGrid h lift r p a K).denominator = (streamDirectionGrid h lift r p b F).denominator ∧
    (streamDirectionGrid h lift r p a K).degree = (streamDirectionGrid h lift r p b F).degree ∧
    (streamDirectionGrid h lift r p a K).mass = (streamDirectionGrid h lift r p b F).mass := by
  rw [streamDirectionGrid_anchor h lift r p a b ha]
  exact ⟨rfl,rfl,rfl⟩

#print axioms streamDirectionGrid_uniform
end Q484.CompareFull
