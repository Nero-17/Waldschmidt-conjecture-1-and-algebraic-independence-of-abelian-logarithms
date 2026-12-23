import JMapSevenN6ProjectionTraceDenominator
import Q484.Projection.ProjectiveChartRename
import Q484.Projection.RatioOpen
import Q484.Projection.TraceTower

open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace Q484.Projection
open ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem n6OverlapNonempty {Y : Scheme.{0}} (V : Y.Opens)
    {D : Type} [Field D] (φ : Γ(Y,V) →+* D) : Nonempty V := by
  rcases V.1.eq_empty_or_nonempty with h|h
  · have hv : V = ⊥ := SetLike.ext' h
    haveI : Subsingleton Γ(Y,V) :=
      CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty hv)
    exact False.elim (zero_ne_one ((map_zero φ).symm.trans
      ((congrArg φ (Subsingleton.elim 0 1)).trans (map_one φ))))
  · simpa using h

private theorem n6RestrictToFraction {X : Scheme.{0}} [IsIntegral X]
    {V W : X.Opens} [Nonempty V] [Nonempty W] (hW : IsAffineOpen W) (h : V ≤ W) :
    ∃ φ : Γ(X,V) →+* FractionRing Γ(X,W),
      ∀ u, φ (X.presheaf.map (homOfLE h).op u) =
        algebraMap Γ(X,W) (FractionRing Γ(X,W)) u := by
  haveI := functionField_isFractionRing_of_isAffineOpen X W hW
  let e : X.functionField ≃ₐ[Γ(X,W)] FractionRing Γ(X,W) :=
    (FractionRing.algEquiv Γ(X,W) X.functionField).symm
  refine ⟨e.toRingEquiv.toRingHom.comp (X.germToFunctionField V).hom, ?_⟩
  intro u
  have hv : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  exact (congrArg e (X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) hv u)).trans
    (e.commutes u)

private theorem n6OverlapExt {ι K : Type} [Field K] (i j : ι)
    {D : Type} [Field D] (φ : Γ(space ι K,overlap K i j) →+* D)
    (f : frac K i →+* D)
    (h : ∀ p : poly K i, φ ((space ι K).presheaf.map
      (homOfLE (overlap_le K i j i j rfl)).op (chartEquiv K i p)) = f (toFrac K i p)) :
    φ = f.comp (overlapHom K i j) := by
  let r := sectionEquiv K i (ratio K i j)
  let v := homOfLE (overlap_le K i j i j rfl)
  letI := ((space ι K).presheaf.map v.op).hom.toAlgebra
  haveI : IsLocalization.Away r Γ(space ι K,overlap K i j) :=
    (affine_U K i).isLocalization_of_eq_basicOpen r v
      ((overlap_eq K i j).trans (ratio_basicOpen K i j).symm)
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := (chartEquiv K i).surjective x
  exact (h p).trans (congrArg f (restrictFrac_left K i j p).symm)

private theorem n6PullRestrict {X Y : Scheme.{0}} (π : X ⟶ Y)
    {V W : Y.Opens} (h : V ≤ W) (u : Γ(Y,W)) :
    π.app V (Y.presheaf.map (homOfLE h).op u) =
      X.presheaf.map ((Opens.map π.base).map (homOfLE h)).op (π.app W u) :=
  ConcreteCategory.congr_hom (π.naturality (homOfLE h).op) u

/-- Pull back the change of coordinates through the given finite projection.
The comparison ring on the target is the fraction ring of the original
none-chart sections, with scalar structure induced by the same q. -/
theorem n6InverseChartIntegral {g : ℕ} {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ space (Option (Fin g)) K)
    [IsFinite π] [IsDominant π] [IsReduced (space (Option (Fin g)) K)]
    [Nonempty (π ⁻¹ᵁ U K (none : Option (Fin g)))]
    (j : Option (Fin g)) (hj : j ≠ none) :
    let i : Option (Fin g) := none
    let W := π ⁻¹ᵁ U K i
    let q := (π.app (U K i)).hom.comp (chartEquiv K i).toRingHom
    letI := q.toAlgebra
    let T := (MvPolynomial.aeval (R := K)
      (chartVar K (⟨j,hj⟩ : {a : Option (Fin g) // a ≠ i}))).toRingHom
    ∃ (_ : FaithfulSMul (poly K i) Γ(X,W))
      (φ : Γ(X,π ⁻¹ᵁ U K j) →+* FractionRing Γ(X,W)),
      φ.comp ((π.app (U K j)).hom.comp (chartEquiv K j).toRingHom) =
        ((algebraMap (frac K i) (FractionRing Γ(X,W))).comp T).comp
          (MvPolynomial.rename (R := K) (swapEquiv i j hj.symm)).toRingHom ∧
      ∀ u, ChartIntegral T (φ u) := by
  intro i W q T
  letI := q.toAlgebra
  obtain ⟨hW,hi,_,_,_⟩ := n6ProjectionTraceDenominator π
  haveI hf : FaithfulSMul (poly K i) Γ(X,W) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  let V := overlap K i j
  let li := overlap_le K i j i j rfl
  let lj := overlap_le K i j j i (mul_comm _ _)
  haveI : Nonempty V := n6OverlapNonempty V (overlapHom K i j)
  haveI : Nonempty (π ⁻¹ᵁ V) := preimageNonempty π V
  obtain ⟨ψ,hψ⟩ := n6RestrictToFraction (X := X) (V := π ⁻¹ᵁ V) (W := W)
    hW ((Opens.map π.base).map (homOfLE li)).le
  let φ := ψ.comp (X.presheaf.map ((Opens.map π.base).map (homOfLE lj)).op).hom
  let f := algebraMap (frac K i) (FractionRing Γ(X,W))
  have hover : ψ.comp (π.app V).hom = f.comp (overlapHom K i j) := by
    apply n6OverlapExt i j
    intro p
    change ψ (π.app V ((space (Option (Fin g)) K).presheaf.map
      (homOfLE li).op (chartEquiv K i p))) = f (toFrac K i p)
    rw [n6PullRestrict]
    refine (hψ (q p)).trans ?_
    exact (IsScalarTower.algebraMap_apply (poly K i) Γ(X,W) (FractionRing Γ(X,W)) p).symm.trans
      (IsScalarTower.algebraMap_apply (poly K i) (frac K i) (FractionRing Γ(X,W)) p)
  let qj := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
  let ren := (MvPolynomial.rename (R := K) (swapEquiv i j hj.symm)).toRingHom
  have compat : φ.comp qj = (f.comp T).comp ren := by
    apply RingHom.ext
    intro p
    change ψ (X.presheaf.map ((Opens.map π.base).map (homOfLE lj)).op
      (π.app (U K j) (chartEquiv K j p))) = f (T (ren p))
    rw [← n6PullRestrict]
    refine (DFunLike.congr_fun hover ((space (Option (Fin g)) K).presheaf.map
      (homOfLE lj).op (chartEquiv K j p))).trans ?_
    exact congrArg f ((restrictFrac_right K i j p).trans (changeChart_rename K i j hj.symm p))
  refine ⟨hf,φ,compat,?_⟩
  intro u
  have fj : qj.Finite := (π.finite_app (U K j) (affine_U K j)).comp
    (RingHom.Finite.of_surjective (chartEquiv K j).toRingHom (chartEquiv K j).surjective)
  have integral := (fj.to_isIntegral u).map φ
  rw [compat] at integral
  exact integral.of_comp

#print axioms n6InverseChartIntegral
end
end Q484.Projection
