import Q484.HeightFull.VectorProjectiveInfinity
import Q484.Projection.ProjectiveChartAlgebra
import Q484.AddFibre.FromSpec

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph Q484.Main
open Q484.Projection.ProjectiveChart Q484.AddFibre
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem vectorPlanePoint (K : Type) [Field K] [Algebra K ℂ] (x y : ℂ) :
    ∃ p : Spec (.of ℂ) ⟶ space (Fin 3) K,
      p ≫ projection (Fin 3) K = fieldSpecMap K ℂ ∧
      ∃ h : inChart p 2, affineCoord p 2 h = ![x,y,1] := by
  let T := Over.mk (projection (Fin 3) K)
  let O := U K (2 : Fin 3)
  let R := Γ(space (Fin 3) K,O)
  letI : Algebra K R := sectionAlgebra (A := T) O
  have ha := affine_U K (2 : Fin 3)
  have ht := sectionAlgebra_fromSpec (A := T) O ha
  let m := chartAlgEquiv K (2 : Fin 3) (by rw [← Category.assoc]; exact ht)
  let f : R →ₐ[K] ℂ := (MvPolynomial.aeval (fun j : {j : Fin 3 // j ≠ 2} =>
    ![x,y,1] j.val)).comp m.symm.toAlgHom
  let q := Spec.map (CommRingCat.ofHom f.toRingHom)
  let p := q ≫ ha.fromSpec
  have hp : inChart p 2 := ha.fromSpec_preimage_self.ge
    (show q (⊥ : PrimeSpectrum ℂ) ∈ (⊤ : (Spec R).Opens) from trivial)
  refine ⟨p,?_,hp,?_⟩
  · change (q ≫ ha.fromSpec) ≫ T.hom = _
    rw [Category.assoc,ht,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun k => f.commutes k)
  funext j
  by_cases hj : j = 2
  · subst j
    exact affineCoord_self p 2 hp
  let a := sectionEquiv K (2 : Fin 3) (ratio K 2 j)
  have he : p.appLE O ⊤ (show ⊤ ≤ p ⁻¹ᵁ O from fun z _ =>
      ha.fromSpec_preimage_self.ge (show q z ∈ (⊤ : (Spec R).Opens) from trivial)) =
      (Scheme.ΓSpecIso R).inv ≫ q.appTop := by
    have hq : ⊤ ≤ q ⁻¹ᵁ ⊤ := le_rfl
    rw [← fromSpec_appLE_self ha ha.fromSpec_preimage_self.ge,
      ← show q.appLE ⊤ ⊤ hq = q.appTop from Scheme.Hom.appLE_eq_app q (U := ⊤),
      Scheme.Hom.appLE_comp_appLE]
  unfold affineCoord sectionValue
  erw [he,← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)]
  refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id (f a)).trans ?_
  have hX : a = m (MvPolynomial.X ⟨j,hj⟩) := (chartEquiv_X K 2 ⟨j,hj⟩).symm
  rw [hX]
  simp [f]

theorem vectorPlaneOnto {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (a₄ a₆ : K)
    (image : ∀ p : Spec (.of ℂ) ⟶ space (Fin 3) K,
      p ≫ projection (Fin 3) K = fieldSpecMap K ℂ →
      ∀ h : inChart p 2, (affineCoord p 2 h 1)^2 = (affineCoord p 2 h 0)^3 +
        algebraMap K ℂ a₄ * affineCoord p 2 h 0 + algebraMap K ℂ a₆ →
      ∃ t : A.pointsOver ℂ, t.toMul.left ≫ e = p)
    (x y : ℂ) (curve : y^2 = x^3 + algebraMap K ℂ a₄*x + algebraMap K ℂ a₆) :
    ∃ t : A.pointsOver ℂ, ∃ h : t.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
      pivotRatios e 2 t h = ![x,y,1] := by
  obtain ⟨p,hp,h,eq⟩ := vectorPlanePoint K x y
  obtain ⟨t,rfl⟩ := image p hp h (by rw [eq]; exact curve)
  exact ⟨t,h,funext fun j => (chartEval e 2 t.toMul h j).trans (congrFun eq j)⟩

#print axioms vectorPlaneOnto
end Q484.HeightFull

