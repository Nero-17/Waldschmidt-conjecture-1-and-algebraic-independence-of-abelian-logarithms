import Q484.SignedFull.DirectSampledOpsPair
import Q484.Tensor.SliceMatrix

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral
open scoped Classical
noncomputable section
variable {X Y F K S V I J W Z : Type} [Field F] [Fintype X] [DecidableEq X]

def gridPolynomial (places : Finset V) (poly : ↥places → Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (z : F) (words : W → List Z) {r : ℕ} (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (v : V) (l : W × Y) (k : Y) (b : Word I J r) :=
  if h : v ∈ places then C z * sliceMatrix (poly ⟨v,h⟩) words ((out b).map C) (input.map C) l k else 0

theorem gridPolynomial_at (places : Finset V) (poly : ↥places → Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (z : F) (words : W → List Z) {r : ℕ} (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (v : ↥places) :
    gridPolynomial places poly z words out input v.val =
      fun l k b => C z * sliceMatrix (poly v) words ((out b).map C) (input.map C) l k := by
  funext l k b
  exact dif_pos v.property

theorem gridPolynomial_eval [Field K] (places : Finset V)
    (poly : ↥places → Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (z : F) (words : W → List Z) {r : ℕ} (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (v : ↥places) (σ : F →+* K) (x : MarkParam I J → K) (l : W × Y) (k : Y) (b : Word I J r) :
    let φ := (eval x).comp (MvPolynomial.map σ)
    φ (gridPolynomial places poly z words out input v.val l k b) =
      sliceMatrix (fun t => (poly v t).map φ) words ((z • out b).map σ) (input.map σ) l k := by
  intro φ
  rw [gridPolynomial_at]
  have hc (a : F) : φ (C a) = σ a := by simp [φ]
  have hm {A B : Type} (M : Matrix A B F) : (M.map (C : F →+* MvPolynomial (MarkParam I J) F)).map φ = M.map σ := by
    ext i j
    exact hc _
  rw [map_mul, hc, ← Matrix.map_apply (f := ⇑φ), sliceMatrix_map, hm, hm]
  simp only [sliceMatrix,Matrix.of_apply,Matrix.mul_apply,Matrix.map_apply,Matrix.smul_apply,
    smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]

#print axioms gridPolynomial_eval
end
end Q484.Signed.Direct
