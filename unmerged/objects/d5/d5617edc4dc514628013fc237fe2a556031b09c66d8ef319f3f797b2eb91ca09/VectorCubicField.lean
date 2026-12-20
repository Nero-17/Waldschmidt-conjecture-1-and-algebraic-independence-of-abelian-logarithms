import Q484.HeightFull.VectorPlaneTripleInj
import Q484.HeightFull.VectorCubicLift
import Q484.Projection.Divisor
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

open MvPolynomial AlgebraicGeometry.Scheme.IdealSheafData
attribute [local instance] MvPolynomial.weightedGradedAlgebra
theorem vectorFieldPoint {K F : Type} [Field K] [NormedField F] [Algebra K F] (a b : K) (x y : F)
    (curve : y^2 = x^3 + algebraMap K F a*x + algebraMap K F b) :
    ∃ p : Spec (.of F) ⟶ space (Fin 3) K,
      p ≫ projection (Fin 3) K = fieldSpecMap K F ∧
      p (⊥ : PrimeSpectrum F) ∈ vectorCubicSet a b ∧
      ∃ h : inChart p 2, affineCoord p 2 h = ![x,y,1] := by
  let T := Over.mk (projection (Fin 3) K)
  let O := U K (2 : Fin 3)
  let R := Γ(space (Fin 3) K,O)
  letI : Algebra K R := sectionAlgebra (A := T) O
  have ha := affine_U K (2 : Fin 3)
  have ht := sectionAlgebra_fromSpec (A := T) O ha
  let m := chartAlgEquiv K (2 : Fin 3) (by rw [← Category.assoc]; exact ht)
  let f : R →ₐ[K] F := (MvPolynomial.aeval (fun j : {j : Fin 3 // j ≠ 2} =>
    ![x,y,1] j.val)).comp m.symm.toAlgHom
  let q := Spec.map (CommRingCat.ofHom f.toRingHom)
  let p := q ≫ ha.fromSpec
  have hp : inChart p 2 := ha.fromSpec_preimage_self.ge
    (show q (⊥ : PrimeSpectrum F) ∈ (⊤ : (Spec R).Opens) from trivial)
  refine ⟨p,?_,?_,hp,?_⟩
  · change (q ≫ ha.fromSpec) ≫ T.hom = _
    rw [Category.assoc,ht,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun k => f.commutes k)
  swap
  funext j
  by_cases hj : j = 2
  · subst j
    exact affineCoord_self p 2 hp
  let sec := sectionEquiv K (2 : Fin 3) (ratio K 2 j)
  have he : p.appLE O ⊤ (show ⊤ ≤ p ⁻¹ᵁ O from fun z _ =>
      ha.fromSpec_preimage_self.ge (show q z ∈ (⊤ : (Spec R).Opens) from trivial)) =
      (Scheme.ΓSpecIso R).inv ≫ q.appTop := by
    have hq : ⊤ ≤ q ⁻¹ᵁ ⊤ := le_rfl
    rw [← fromSpec_appLE_self ha ha.fromSpec_preimage_self.ge,
      ← show q.appLE ⊤ ⊤ hq = q.appTop from Scheme.Hom.appLE_eq_app q (U := ⊤),
      Scheme.Hom.appLE_comp_appLE]
  unfold affineCoord sectionValue
  erw [he,← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)]
  refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of F)).inv_hom_id (f sec)).trans ?_
  have hX : sec = m (MvPolynomial.X ⟨j,hj⟩) := (chartEquiv_X K 2 ⟨j,hj⟩).symm
  rw [hX]
  unfold f
  rw [AlgHom.comp_apply,AlgEquiv.coe_algHom,AlgEquiv.symm_apply_apply,aeval_X]
  rfl
  change p (⊥ : PrimeSpectrum F) ∉ Proj.basicOpen (grading (Fin 3) K) (vectorCubicForm a b)
  intro hn
  have hg : (vectorCubicForm a b).IsHomogeneous 3 :=
    ((((isHomogeneous_X_pow (R := K) (1 : Fin 3) 2).mul (isHomogeneous_X K 2)).sub
      (isHomogeneous_X_pow 0 3)).sub ((isHomogeneous_C_mul_X a 0).mul
      (isHomogeneous_X_pow 2 2))).sub ((isHomogeneous_C (Fin 3) b).mul (isHomogeneous_X_pow 2 3))
  have hmem : p (⊥ : PrimeSpectrum F) ∈ (space (Fin 3) K).basicOpen
      (chartEquiv K 2 (specialize K 2 (vectorCubicForm a b))) := by
    rw [← basicOpen_specialize K 2 _ hg,Proj.basicOpen_mul]
    exact ⟨hp,hn⟩
  have nz := (eval_nonzero p _ hp).mpr hmem
  apply nz
  unfold sectionValue
  have he : p.appLE O ⊤ (show ⊤ ≤ p ⁻¹ᵁ O from fun z _ =>
      ha.fromSpec_preimage_self.ge (show q z ∈ (⊤ : (Spec R).Opens) from trivial)) =
      (Scheme.ΓSpecIso R).inv ≫ q.appTop := by
    have hq : ⊤ ≤ q ⁻¹ᵁ ⊤ := le_rfl
    rw [← fromSpec_appLE_self ha ha.fromSpec_preimage_self.ge,
      ← show q.appLE ⊤ ⊤ hq = q.appTop from Scheme.Hom.appLE_eq_app q (U := ⊤),
      Scheme.Hom.appLE_comp_appLE]
  erw [he,← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)]
  refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of F)).inv_hom_id
    (f (m (specialize K 2 (vectorCubicForm a b))))).trans ?_
  unfold f
  rw [AlgHom.comp_apply,AlgEquiv.coe_algHom,AlgEquiv.symm_apply_apply]
  simp [vectorCubicForm,specialize,eval₂Hom_X',eval₂Hom_C,curve]
  <;> ring

theorem vectorFieldOnto {K F : Type} [Field K] [NormedField F] [Algebra K F] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (a₄ a₆ : K)
    [IsClosedImmersion e] (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a₄ a₆))
    (x y : F) (curve : y^2 = x^3 + algebraMap K F a₄*x + algebraMap K F a₆) :
    ∃ t : A.pointsOver F, ∃ h : t.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      pivotRatios e 2 t h = ![x,y,1] := by
  obtain ⟨p,hp,hm,h,eq⟩ := vectorFieldPoint a₄ a₆ x y curve
  have hk : e.ker ≤ p.ker := by
    rw [← map_bot p, le_map_iff_comap_le, le_bot_iff,
      ← support_eq_top_iff, support_comap, ← top_le_iff]
    intro z _
    apply e.range_subset_ker_support
    rw [image,Subsingleton.elim z (⊥ : PrimeSpectrum F)]
    exact hm
  let g := IsClosedImmersion.lift e p hk
  have hg : g ≫ e = p := IsClosedImmersion.lift_fac _ _ _
  have hw : g ≫ A.variety.hom = fieldSpecMap K F := by rw [← he,← Category.assoc,hg,hp]
  let t : A.pointsOver F := Additive.ofMul (Over.homMk g hw)
  have hq : t.toMul.left ≫ e = p := hg
  rw [← hq] at h
  have eq' : affineCoord (t.toMul.left ≫ e) 2 h = ![x,y,1] := by
    revert h
    rw [hq]
    exact fun h => eq
  exact ⟨t,h,funext fun j => (chartEval e 2 t.toMul h j).trans (congrFun eq' j)⟩

theorem vectorFieldInfinityPoint {K F : Type} [Field K] [NormedField F] [Algebra K F] (a b : K) :
    ∃ p : Spec (.of F) ⟶ space (Fin 3) K,
      p ≫ projection (Fin 3) K = fieldSpecMap K F ∧
      p (⊥ : PrimeSpectrum F) ∈ vectorCubicSet a b ∧
      ∃ h : inChart p 1, affineCoord p 1 h = ![(0:F),1,0] := by
  let T := Over.mk (projection (Fin 3) K)
  let O := U K (1 : Fin 3)
  let R := Γ(space (Fin 3) K,O)
  letI : Algebra K R := sectionAlgebra (A := T) O
  have ha := affine_U K (1 : Fin 3)
  have ht := sectionAlgebra_fromSpec (A := T) O ha
  let m := chartAlgEquiv K (1 : Fin 3) (by rw [← Category.assoc]; exact ht)
  let f : R →ₐ[K] F := (MvPolynomial.aeval (fun j : {j : Fin 3 // j ≠ 1} =>
    ![(0:F),1,0] j.val)).comp m.symm.toAlgHom
  let q := Spec.map (CommRingCat.ofHom f.toRingHom)
  let p := q ≫ ha.fromSpec
  have hp : inChart p 1 := ha.fromSpec_preimage_self.ge
    (show q (⊥ : PrimeSpectrum F) ∈ (⊤ : (Spec R).Opens) from trivial)
  refine ⟨p,?_,?_,hp,?_⟩
  · change (q ≫ ha.fromSpec) ≫ T.hom = _
    rw [Category.assoc,ht,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun k => f.commutes k)
  swap
  funext j
  by_cases hj : j = 1
  · subst j
    exact affineCoord_self p 1 hp
  let sec := sectionEquiv K (1 : Fin 3) (ratio K 1 j)
  have he : p.appLE O ⊤ (show ⊤ ≤ p ⁻¹ᵁ O from fun z _ =>
      ha.fromSpec_preimage_self.ge (show q z ∈ (⊤ : (Spec R).Opens) from trivial)) =
      (Scheme.ΓSpecIso R).inv ≫ q.appTop := by
    have hq : ⊤ ≤ q ⁻¹ᵁ ⊤ := le_rfl
    rw [← fromSpec_appLE_self ha ha.fromSpec_preimage_self.ge,
      ← show q.appLE ⊤ ⊤ hq = q.appTop from Scheme.Hom.appLE_eq_app q (U := ⊤),
      Scheme.Hom.appLE_comp_appLE]
  unfold affineCoord sectionValue
  erw [he,← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)]
  refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of F)).inv_hom_id (f sec)).trans ?_
  have hX : sec = m (MvPolynomial.X ⟨j,hj⟩) := (chartEquiv_X K 1 ⟨j,hj⟩).symm
  rw [hX]
  unfold f
  rw [AlgHom.comp_apply,AlgEquiv.coe_algHom,AlgEquiv.symm_apply_apply,aeval_X]
  rfl
  change p (⊥ : PrimeSpectrum F) ∉ Proj.basicOpen (grading (Fin 3) K) (vectorCubicForm a b)
  intro hn
  have hg : (vectorCubicForm a b).IsHomogeneous 3 :=
    ((((isHomogeneous_X_pow (R := K) (1 : Fin 3) 2).mul (isHomogeneous_X K 2)).sub
      (isHomogeneous_X_pow 0 3)).sub ((isHomogeneous_C_mul_X a 0).mul
      (isHomogeneous_X_pow 2 2))).sub ((isHomogeneous_C (Fin 3) b).mul (isHomogeneous_X_pow 2 3))
  have hmem : p (⊥ : PrimeSpectrum F) ∈ (space (Fin 3) K).basicOpen
      (chartEquiv K 1 (specialize K 1 (vectorCubicForm a b))) := by
    rw [← basicOpen_specialize K 1 _ hg,Proj.basicOpen_mul]
    exact ⟨hp,hn⟩
  have nz := (eval_nonzero p _ hp).mpr hmem
  apply nz
  unfold sectionValue
  have he : p.appLE O ⊤ (show ⊤ ≤ p ⁻¹ᵁ O from fun z _ =>
      ha.fromSpec_preimage_self.ge (show q z ∈ (⊤ : (Spec R).Opens) from trivial)) =
      (Scheme.ΓSpecIso R).inv ≫ q.appTop := by
    have hq : ⊤ ≤ q ⁻¹ᵁ ⊤ := le_rfl
    rw [← fromSpec_appLE_self ha ha.fromSpec_preimage_self.ge,
      ← show q.appLE ⊤ ⊤ hq = q.appTop from Scheme.Hom.appLE_eq_app q (U := ⊤),
      Scheme.Hom.appLE_comp_appLE]
  erw [he,← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)]
  refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of F)).inv_hom_id
    (f (m (specialize K 1 (vectorCubicForm a b))))).trans ?_
  unfold f
  rw [AlgHom.comp_apply,AlgEquiv.coe_algHom,AlgEquiv.symm_apply_apply]
  simp [vectorCubicForm,specialize,eval₂Hom_X']

theorem vectorFieldInfinity {K F : Type} [Field K] [NormedField F] [Algebra K F] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (a₄ a₆ : K)
    [IsClosedImmersion e] (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a₄ a₆)) :
    ∃ t : A.pointsOver F, ∃ h : t.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 1,
      pivotRatios e 1 t h = ![(0:F),1,0] := by
  obtain ⟨p,hp,hm,h,eq⟩ := vectorFieldInfinityPoint (F := F) a₄ a₆
  have hk : e.ker ≤ p.ker := by
    rw [← map_bot p, le_map_iff_comap_le, le_bot_iff,
      ← support_eq_top_iff, support_comap, ← top_le_iff]
    intro z _
    apply e.range_subset_ker_support
    rw [image,Subsingleton.elim z (⊥ : PrimeSpectrum F)]
    exact hm
  let g := IsClosedImmersion.lift e p hk
  have hg : g ≫ e = p := IsClosedImmersion.lift_fac _ _ _
  have hw : g ≫ A.variety.hom = fieldSpecMap K F := by rw [← he,← Category.assoc,hg,hp]
  let t : A.pointsOver F := Additive.ofMul (Over.homMk g hw)
  have hq : t.toMul.left ≫ e = p := hg
  rw [← hq] at h
  have eq' : affineCoord (t.toMul.left ≫ e) 1 h = ![(0:F),1,0] := by
    revert h
    rw [hq]
    exact fun h => eq
  exact ⟨t,h,funext fun j => (chartEval e 1 t.toMul h j).trans (congrFun eq' j)⟩

open Q484.Curve WeierstrassCurve.Projective
set_option quotPrecheck false
variable {K F : Type} [Field K] [NormedField F] [Algebra K F]
    [DecidableEq F] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K)
local notation "C₀" => (W.baseChange F).toProjective

theorem vectorCubicField [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (P : A.pointsOver F → ellipticTriple C₀)
    (hp : ∀ y : A.pointsOver F, Normalized (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) (P y).val) :
    Function.Surjective (fun y => tripleToAffine C₀ (P y)) := by
  intro Q
  cases Q with
  | zero =>
    obtain ⟨t,ht,eq⟩ := vectorFieldInfinity (F := F) e W.a₄ W.a₆ he image
    have hz : ¬inChart (t.toMul.left ≫ e) 2 := by
      intro hm
      apply (affineCoord_ne (t.toMul.left ≫ e) 1 ht 2).mpr hm
      exact (chartEval e 1 t.toMul ht 2).symm.trans (congrFun eq 2)
    have h : (P t).val 2 = 0 := not_ne_iff.mp (fun hn => hz (((hp t).mem 2).mp hn))
    refine ⟨t,?_⟩
    change Point.toAffine C₀ (P t).val = _
    rw [Point.toAffine_of_Z_eq_zero h]
    rfl
  | some x y hxy =>
    have eq := (WeierstrassCurve.Affine.equation_iff _ _).mp hxy.1
    simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁,h₂,h₃,map_zero,
      zero_mul,add_zero] at eq
    obtain ⟨t,ht,hc⟩ := vectorFieldOnto e W.a₄ W.a₆ he image x y eq
    have hn := ((hp t).mem 2).mpr ht
    have coord (j : Fin 3) : (P t).val j / (P t).val 2 = ![x,y,1] j := by
      rw [(hp t).chart 2 ht j,mul_div_cancel_left₀ _ hn]
      exact (chartEval e 2 t.toMul ht j).symm.trans (congrFun hc j)
    refine ⟨t,?_⟩
    change Point.toAffine C₀ (P t).val = _
    rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff C₀ _).mpr (P t).property) hn,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨coord 0,coord 1⟩

#print axioms vectorCubicField
end Q484.HeightFull





