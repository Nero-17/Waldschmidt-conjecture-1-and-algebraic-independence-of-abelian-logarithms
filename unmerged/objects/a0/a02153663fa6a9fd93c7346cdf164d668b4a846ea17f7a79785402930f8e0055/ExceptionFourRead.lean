import Q484.Crystal.ExceptionFourDescent

namespace Q484.Crystal

open Matrix
variable {R K ι β : Type} [CommRing R] [Field K]

/-- Coordinate expansion on ordered slots. A term chooses its own
positive and negative rows and one column at each label. -/
def exceptionFourReadPoly (terms : Finset β) (s t : β → Finset ι)
    (col : β → ι → Fin 2) (coeff : β → R)
    (T : ι → Matrix (Fin 2) (Fin 2) R) : R :=
  ∑ h ∈ terms, coeff h * (∏ i ∈ s h, T i 0 (col h i)) * (∏ i ∈ t h, T i 1 (col h i))

/-- R can be the polynomial ring over the algebraic coefficient field.
The equality holds at every specialization and for every finite linear
combination of terms with the given two weights. -/
theorem exceptionFourReadNode (φ : R →+* K)
    (terms : Finset β) (s t : β → Finset ι) (col : β → ι → Fin 2)
    (coeff : β → R) (T : ι → Matrix (Fin 2) (Fin 2) R)
    (m : ℕ) (hs : ∀ h ∈ terms, (s h).card = m) (ht : ∀ h ∈ terms, (t h).card = m)
    (P U : Matrix (Fin 2) (Fin 2) K) (a b τ : K) (hp : P.det ≠ 0)
    (hu : U = P * !![a,0;0,b]) (hτ : U.det = τ) :
    P.det^m * exceptionFourReadPoly terms s t col (fun h => φ (coeff h))
      (fun i => P⁻¹ * (U * (T i).map φ)) =
      τ^m * φ (exceptionFourReadPoly terms s t col coeff T) := by
  have det : P.det * a * b = τ := by
    rw [← hτ, hu, Matrix.det_mul, Matrix.det_fin_two (A := !![a,0;0,b])]
    simp [mul_assoc]
  have he (i : ι) : P⁻¹ * (U * (T i).map φ) =
      !![a,0;0,b] * (T i).map φ := by
    rw [hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hp), Matrix.one_mul]
  unfold exceptionFourReadPoly
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro h hh
  have e := exceptionFourWeightZero P.det (φ (coeff h)) 1 a b τ
    one_ne_zero det (s h) (t h) (hs h hh) (ht h hh)
    (fun i => φ (T i 0 (col h i))) (fun i => φ (T i 1 (col h i)))
  simp only [he]
  simpa [Matrix.mul_apply, Fin.sum_univ_two, map_prod, mul_assoc] using e

/-- At the true parameter the common torus factor cancels before
evaluation. Specialize A i to the matrix product g i * X (source i). -/
theorem exceptionFourReadTrue (φ : R →+* K)
    (terms : Finset β) (s t : β → Finset ι) (col : β → ι → Fin 2)
    (coeff : β → R) (T : ι → Matrix (Fin 2) (Fin 2) R)
    (m : ℕ) (hs : ∀ h ∈ terms, (s h).card = m) (ht : ∀ h ∈ terms, (t h).card = m)
    (d : K) (hd : d ≠ 0) (A : ι → Matrix (Fin 2) (Fin 2) K)
    (he : ∀ i, (T i).map φ = !![d,0;0,d⁻¹] * A i) :
    φ (exceptionFourReadPoly terms s t col coeff T) =
      exceptionFourReadPoly terms s t col (fun h => φ (coeff h)) A := by
  unfold exceptionFourReadPoly
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro h hh
  have e := exceptionFourWeightZero 1 (φ (coeff h)) d 1 1 1 hd (by simp)
    (s h) (t h) (hs h hh) (ht h hh)
    (fun i => A i 0 (col h i)) (fun i => A i 1 (col h i))
  have hentry (i : ι) (j k : Fin 2) : φ (T i j k) = (!![d,0;0,d⁻¹] * A i) j k :=
    congrArg (fun B : Matrix (Fin 2) (Fin 2) K => B j k) (he i)
  simpa [map_prod, hentry, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] using e

#print axioms exceptionFourReadNode
#print axioms exceptionFourReadTrue
end Q484.Crystal
