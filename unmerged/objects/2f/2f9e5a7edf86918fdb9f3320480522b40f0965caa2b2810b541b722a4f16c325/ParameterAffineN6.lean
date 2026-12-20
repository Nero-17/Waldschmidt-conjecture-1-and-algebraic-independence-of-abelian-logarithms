import Q484.Unnumbered.ParameterFractionN6
import Q484.Curve.StollArcFraction

namespace Q484.Unnumbered
open Q484.Geometry Q484.Curve CategoryTheory AlgebraicGeometry MvPolynomial
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem parameter_affine {K : Type} [Field K] (C : Over (Spec (.of K)))
    (x : fieldSource K ⟶ C) (U : C.left.Opens) (hu : pointSupport C x ∈ U)
    (hU : IsAffineOpen U) (t w : Γ(C.left,U))
    (ht : sectionValue U t x.left hu = 0) (hw : sectionValue U w x.left hu = 0)
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) ![t,w]))
    (a : Lie.localRing C x) :
    ∃ (c : K) (r s : Lie.localRing C x),
      a = Lie.constants C x c + r * stollArcGerm C x U hu t + s * stollArcGerm C x U hu w := by
  let G := stollArcGerm C x U hu
  have hm (f : MvPolynomial (Fin 2) K) :
      G (aeval ![t,w] f) = aeval ![G t,G w] f := by
    induction f using MvPolynomial.induction_on with
    | C c => rw [aeval_C, AlgHom.commutes, aeval_C]
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | mul_X f i hf =>
      rw [map_mul, map_mul, hf, aeval_X, map_mul, aeval_X]
      fin_cases i <;> rfl
  refine parameter_fraction (K := K) (G t) (G w) ?_ a
  intro z
  let y : U := ⟨pointSupport C x,hu⟩
  letI : Algebra Γ(C.left,U) (stollStalk C x) :=
    TopCat.Presheaf.algebra_section_stalk C.left.presheaf y
  let M := (hU.primeIdealOf y).asIdeal.primeCompl
  letI : IsLocalization M (stollStalk C x) := hU.isLocalization_stalk y
  obtain ⟨⟨b,d⟩,hd⟩ := IsLocalization.surj M (show stollStalk C x from z)
  obtain ⟨f,hf⟩ := gen b
  obtain ⟨g,hg⟩ := gen d.val
  refine ⟨f,g,?_,?_⟩
  · have hd' : IsUnit (G d.val) := IsLocalization.map_units (stollStalk C x) d
    have hz := (hd'.map (Lie.augmentation C x)).ne_zero
    have ht' : Lie.augmentation C x (G t) = 0 :=
      (stoll_augmentation_section (A := C) (e := x) U hu t).trans ht
    have hw' : Lie.augmentation C x (G w) = 0 :=
      (stoll_augmentation_section (A := C) (e := x) U hu w).trans hw
    have he (p : MvPolynomial (Fin 2) K) :
        Lie.augmentation C x (aeval ![G t,G w] p) =
        Lie.augmentation C x (algebraMap K (stollStalk C x) (eval 0 p)) := by
      induction p using MvPolynomial.induction_on with
      | C c => rw [aeval_C, eval_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i _ =>
        fin_cases i <;> simp [ht',hw']
    rw [← hg, hm, he] at hz
    intro h
    exact hz (by rw [h, map_zero, map_zero])
  · rw [← hm, ← hm, hf, hg]
    exact hd

#print axioms parameter_affine
end Q484.Unnumbered
