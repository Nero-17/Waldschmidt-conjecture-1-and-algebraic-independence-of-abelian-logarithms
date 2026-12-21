import Mathlib
namespace Q484.Height.SegreChart
open MvPolynomial
variable {I : Type} (K : Type) [Field K] (a : I) [DecidableEq I]
noncomputable def dehomVar (i : I) : MvPolynomial {i : I // i ≠ a} K :=
  if h : i = a then 1 else X ⟨i, h⟩
noncomputable def dehom :
    MvPolynomial I K →ₐ[K] MvPolynomial {i : I // i ≠ a} K :=
  aeval (dehomVar K a)
noncomputable def dehomSection :
    MvPolynomial {i : I // i ≠ a} K →ₐ[K] MvPolynomial I K :=
  aeval fun i => X i.val
@[simp] theorem dehom_pivot : dehom K a (X a) = 1 := by
  simp [dehom, dehomVar]
@[simp] theorem dehom_nonpivot (i : {i : I // i ≠ a}) :
    dehom K a (X i.val) = X i := by
  simp [dehom, dehomVar, i.property]
theorem dehom_monomial (d : I →₀ ℕ) (r : K) :
    dehom K a (monomial d r) =
      C r * d.prod (fun i n => dehomVar K a i ^ n) := by
  simp only [dehom, aeval_monomial, algebraMap_eq]
theorem dehom_section :
    (dehom K a).comp (dehomSection K a) = AlgHom.id K _ := by
  ext i
  simp [dehomSection]
theorem dehom_surjective : Function.Surjective (dehom K a) := by
  intro f
  exact ⟨dehomSection K a f, DFunLike.congr_fun (dehom_section K a) f⟩
end Q484.Height.SegreChart
