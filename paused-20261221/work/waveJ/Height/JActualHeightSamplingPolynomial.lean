import JActualHeightSampling
import Mathlib.Algebra.MvPolynomial.Eval
namespace Q484.Height
open MvPolynomial
variable {R A I J S σ : Type*} [CommRing R] [CommRing A]

def actualSampleMap (f : R →+* A) (z : R × (I → R × R) × (J → R) × S) :
    A × (I → A × A) × (J → A) × S :=
  (f z.1, fun i => (f (z.2.1 i).1, f (z.2.1 i).2), f ∘ z.2.2.1, z.2.2.2)

theorem actualSamplePolynomial (f : R →+* A) (values : σ → A)
    (left right : J → I) (n : MvPolynomial σ R) (q t χ : I → MvPolynomial σ R)
    (g : J → MvPolynomial σ R)
    (z : MvPolynomial σ R × (I → MvPolynomial σ R × MvPolynomial σ R) ×
      (J → MvPolynomial σ R) × S) :
    let e := eval₂Hom f values
    let k := actualSamplingEquiv (S := S) left right n q t χ g
    let h := actualSamplingEquiv (S := S) left right (e n) (e ∘ q) (e ∘ t) (e ∘ χ) (e ∘ g)
    actualSampleMap e (k z) = h (actualSampleMap e z) ∧
    actualSampleMap e (k.symm z) = h.symm (actualSampleMap e z) := by
  intro e k h
  rcases z with ⟨x,v,u,s⟩
  constructor <;> refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
    funext i <;> simp [actualSampleMap, k, h, actualSamplingEquiv, Function.comp_def]
end Q484.Height
