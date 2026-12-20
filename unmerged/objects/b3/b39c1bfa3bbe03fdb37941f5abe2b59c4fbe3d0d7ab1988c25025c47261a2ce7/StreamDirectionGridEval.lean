import Q484.SingleCrystal.StreamDirectionGrid
import Q484.JointCrystal.ManyDirectionNodeRename
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
variable {K S I J : Type} [Field K] [NumberField K] {d D : ℕ}
    [Fintype S] [DecidableEq S] (h : Fin d ≃ Letter S)
    (lift : S × Fin 5 → MarkParam I J) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (a y : ManyNode S D)

theorem streamDirectionGrid_eval (x : MarkParam I J → K)
    (hx : ∀ j, x (lift j) = algebraMap ℚ K (manyNaturalPoint y j)) (ψ : K →+* ℂ) :
    (fun i => ψ (eval x ((streamDirectionGrid h lift r p a K).coeff i))) =
      fun i => polyH (2*r) (tensorPower (2*r)) (manyJetBlock (manyNodeMatrix ℂ y))
        (manyJetBlock (manyNodeMatrix ℂ a)) (manyDirection S ℂ)
        (manyGridValue p y) (manyGridValue p a) (h ∘ i) := by
  simp only [streamDirectionGrid_coeff]
  exact manyDirectionNodeRename h r p a y lift x hx ψ

theorem streamDirectionGrid_true {E : Type} [Field E] (τ : K →+* E) (z : MarkParam I J → E)
    (hz : eval₂Hom (τ.comp (algebraMap ℚ K)) (z ∘ lift) (manyVariableEquation p) = 0)
    (i : Fin (2*r) → Fin d) :
    eval z (MvPolynomial.map τ ((streamDirectionGrid h lift r p a K).coeff i)) =
      τ (pureCoordinates (2*r) (manyDirection S K ∘ h) i) := by
  rw [streamDirectionGrid_coeff]
  exact manyDirectionNodeRename_true h r p a lift τ z hz i

#print axioms streamDirectionGrid_eval
#print axioms streamDirectionGrid_true
end Q484.CompareFull
