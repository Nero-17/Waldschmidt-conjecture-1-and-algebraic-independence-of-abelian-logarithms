import Mathlib

namespace Q484.Height.SegreChart

open MvPolynomial

variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)
  [DecidableEq I] [DecidableEq J]

noncomputable def chartMap :
    MvPolynomial {ij : I × J // ij ≠ (a,b)} K →ₐ[K]
      MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K :=
  aeval fun ij =>
    (if hi : ij.val.1 = a then 1 else X (Sum.inl ⟨ij.val.1, hi⟩)) *
    (if hj : ij.val.2 = b then 1 else X (Sum.inr ⟨ij.val.2, hj⟩))

theorem chartMap_surjective : Function.Surjective (chartMap K a b) := by
  let liftVar : ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) →
      MvPolynomial {ij : I × J // ij ≠ (a,b)} K
    | .inl i => X ⟨(i.val,b), fun h => i.property (congrArg Prod.fst h)⟩
    | .inr j => X ⟨(a,j.val), fun h => j.property (congrArg Prod.snd h)⟩
  have h : (chartMap K a b).comp (aeval liftVar) = AlgHom.id K _ := by
    ext v
    cases v with
    | inl i => simp [liftVar, chartMap, i.property]
    | inr j => simp [liftVar, chartMap, j.property]
  intro f
  exact ⟨aeval liftVar f, DFunLike.congr_fun h f⟩

#print axioms chartMap_surjective
end Q484.Height.SegreChart
