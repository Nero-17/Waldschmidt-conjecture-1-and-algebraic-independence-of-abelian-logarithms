import Q484.Crystal.ExceptionNeroRealizationSourceTower
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction

theorem sourceFactors {K L I : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    {A : AbelianVariety K} {W : I × Fin 4 → WeierstrassCurve.Affine K}
    (f : fieldRows A.variety L ≃+ (∀ a, Point ((W a).baseChange L)))
    (hf : ∀ (gal : L ≃ₐ[K] L) x a, f (gal • x) a = gal • f x a) :
    ∃ incl : ∀ a, Point ((W a).baseChange L) →+ fieldRows A.variety L,
      (∀ a, Function.Injective (incl a)) ∧
      ∀ a (gal : L ≃ₐ[K] L) x, incl a (gal • x) = gal • incl a x := by
  classical
  let inc (a : I × Fin 4) : Point ((W a).baseChange L) →+ (∀ b, Point ((W b).baseChange L)) :=
    { toFun := fun x => Pi.single a x
      map_zero' := by simp
      map_add' := by
        intro x y
        funext b
        by_cases h : b = a
        · subst b
          simp
        · simp [Pi.single_eq_of_ne h] }
  refine ⟨fun a => f.symm.toAddMonoidHom.comp (inc a),?_,?_⟩
  · intro a x y h
    have he := congrArg (fun z => f z a) h
    simpa [inc] using he
  · intro a gal x
    apply f.injective
    funext b
    rw [hf]
    by_cases h : b = a
    · subst b
      simp [inc]
    · simp [inc,Pi.single_eq_of_ne h]

end Q484.Crystal.NeroFirstCopy

