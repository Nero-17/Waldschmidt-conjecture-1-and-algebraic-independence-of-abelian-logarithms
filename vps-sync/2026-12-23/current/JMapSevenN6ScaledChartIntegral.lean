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

private theorem scaledOverlapNonempty {Y : Scheme.{0}} (V : Y.Opens)
    {D : Type} [Field D] (φ : Γ(Y,V) →+* D) : Nonempty V := by
  rcases V.1.eq_empty_or_nonempty with h|h
  · have hv : V = ⊥ := SetLike.ext' h
    haveI : Subsingleton Γ(Y,V) :=
      CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty hv)
    exact False.elim (zero_ne_one ((map_zero φ).symm.trans
      ((congrArg φ (Subsingleton.elim 0 1)).trans (map_one φ))))
  · simpa using h

private theorem scaledRestrictToFraction {X : Scheme.{0}} [IsIntegral X]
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

private theorem scaledOverlapExt {ι K : Type} [Field K] (i j : ι)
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

private theorem scaledNatural {X Y : Scheme.{0}} (π : X ⟶ Y)
    {V W : Y.Opens} {O : X.Opens} (h : O ≤ π ⁻¹ᵁ V)
    (k : V ≤ W) (l : O ≤ π ⁻¹ᵁ W) (s : Γ(Y,W)) :
    π.appLE V O h (Y.presheaf.map (homOfLE k).op s) =
      X.presheaf.map (homOfLE l).op (π.app W s) :=
  ConcreteCategory.congr_hom (π.map_appLE h (homOfLE k).op) s

private theorem scaledInverse {I K : Type} [Field K] (i j : I) (hj : j ≠ i) :
    restrictFrac K i j j (overlap_le K i j j i (mul_comm _ _))
      (MvPolynomial.X (⟨i,hj.symm⟩ : {k : I // k ≠ j})) =
      (toFrac K i (MvPolynomial.X (⟨j,hj⟩ : {k : I // k ≠ i})))⁻¹ := by
  rw [restrictFrac_X K i j j i (mul_comm _ _)]
  simp [evalFrac,specialize,hj,one_div]

/-- Both chart maps are evaluated by the same germ map from the actual
intersection. The regular representative is only required on the second chart. -/
theorem n6ScaledChartIntegral {g : ℕ} {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ space (Option (Fin g)) K)
    [IsFinite π] [IsDominant π] [IsReduced (space (Option (Fin g)) K)]
    [Nonempty (π ⁻¹ᵁ U K (none : Option (Fin g)))]
    (j : Option (Fin g)) (hj : j ≠ none) :
    let i : Option (Fin g) := none
    let W := π ⁻¹ᵁ U K i
    let Wj := π ⁻¹ᵁ U K j
    let O := W ⊓ Wj
    let res₀ := (X.presheaf.map (homOfLE (inf_le_left : O ≤ W)).op).hom
    let resJ := (X.presheaf.map (homOfLE (inf_le_right : O ≤ Wj)).op).hom
    let q := (π.app (U K i)).hom.comp (chartEquiv K i).toRingHom
    let qj := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
    let rj := π.app (U K j) (sectionEquiv K j (ratio K j i))
    let idx : {k : Option (Fin g) // k ≠ i} := ⟨j,hj⟩
    let z := toFrac K i (MvPolynomial.X idx)
    let T := (MvPolynomial.aeval (R := K) (chartVar K idx)).toRingHom
    let ιB := algebraMap Γ(X,W) (FractionRing Γ(X,W))
    letI := q.toAlgebra
    ∃ (_ : FaithfulSMul (poly K i) Γ(X,W))
      (ψ : Γ(X,O) →+* FractionRing Γ(X,W)),
      (∀ w, ψ (res₀ w) = ιB w) ∧
      ψ (resJ rj) = (ιB (q (MvPolynomial.X idx)))⁻¹ ∧
      (ψ.comp resJ).comp qj =
        ((algebraMap (frac K i) (FractionRing Γ(X,W))).comp T).comp
          (MvPolynomial.rename (R := K) (swapEquiv i j hj.symm)).toRingHom ∧
      ∀ (M : ℕ) (x : Γ(X,W)) (u : Γ(X,Wj)),
        resJ u = (resJ rj)^M * res₀ x →
        ChartIntegral T ((z⁻¹)^M • ιB x) := by
  intro i W Wj O res₀ resJ q qj rj idx z T ιB
  letI := q.toAlgebra
  obtain ⟨hW,hi,hfin,_,_⟩ := n6ProjectionTraceDenominator π
  haveI hf : FaithfulSMul (poly K i) Γ(X,W) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  haveI : Module.Finite (poly K i) Γ(X,W) := hfin
  let V := overlap K i j
  let li := overlap_le K i j i j rfl
  let lj := overlap_le K i j j i (mul_comm _ _)
  have eqO : O = π ⁻¹ᵁ V := by
    unfold V
    rw [overlap_eq,Scheme.Hom.preimage_inf]
  haveI : Nonempty V := scaledOverlapNonempty V (overlapHom K i j)
  haveI : Nonempty O := by rw [eqO]; exact preimageNonempty π V
  obtain ⟨ψ,hψ⟩ := scaledRestrictToFraction (X := X) (V := O) (W := W) hW inf_le_left
  let f := algebraMap (frac K i) (FractionRing Γ(X,W))
  have tower (p : poly K i) : ιB (q p) = f (toFrac K i p) :=
    (IsScalarTower.algebraMap_apply (poly K i) Γ(X,W) (FractionRing Γ(X,W)) p).symm.trans
      (IsScalarTower.algebraMap_apply (poly K i) (frac K i) (FractionRing Γ(X,W)) p)
  have hover : ψ.comp (π.appLE V O eqO.le).hom = f.comp (overlapHom K i j) := by
    apply scaledOverlapExt i j
    intro p
    change ψ (π.appLE V O eqO.le ((space (Option (Fin g)) K).presheaf.map
      (homOfLE li).op (chartEquiv K i p))) = f (toFrac K i p)
    rw [scaledNatural π eqO.le li (show O ≤ W from inf_le_left)]
    exact (hψ (q p)).trans (tower p)
  let φ := ψ.comp resJ
  have right (p : poly K j) : φ (qj p) = f (restrictFrac K i j j lj p) := by
    change ψ (X.presheaf.map (homOfLE (inf_le_right : O ≤ Wj)).op
      (π.app (U K j) (chartEquiv K j p))) = _
    rw [← scaledNatural π eqO.le lj (show O ≤ Wj from inf_le_right)]
    exact DFunLike.congr_fun hover ((space (Option (Fin g)) K).presheaf.map
      (homOfLE lj).op (chartEquiv K j p))
  let ren := (MvPolynomial.rename (R := K) (swapEquiv i j hj.symm)).toRingHom
  have compat : φ.comp qj = (f.comp T).comp ren := by
    apply RingHom.ext
    intro p
    exact (right p).trans (congrArg f
      ((restrictFrac_right K i j p).trans (changeChart_rename K i j hj.symm p)))
  have hr : ψ (resJ rj) = (f z)⁻¹ := by
    let k : {a : Option (Fin g) // a ≠ j} := ⟨i,hj.symm⟩
    have hq : qj (MvPolynomial.X k) = rj :=
      congrArg (π.app (U K j)).hom (chartEquiv_X K j k)
    change φ rj = (f z)⁻¹
    rw [← hq,right,scaledInverse i j hj,map_inv₀]
  refine ⟨hf,ψ,hψ,hr.trans (congrArg Inv.inv (tower (MvPolynomial.X idx)).symm),compat,?_⟩
  intro M x u hu
  have fj : qj.Finite := (π.finite_app (U K j) (affine_U K j)).comp
    (RingHom.Finite.of_surjective (chartEquiv K j).toRingHom (chartEquiv K j).surjective)
  have integral := (fj.to_isIntegral u).map φ
  rw [compat] at integral
  have hval : φ u = (z⁻¹)^M • ιB x := by
    change ψ (resJ u) = _
    rw [hu,map_mul,map_pow,hr,show ψ (res₀ x) = ιB x from hψ x,Algebra.smul_def]
    change (f z)⁻¹ ^ M * ιB x = f (z⁻¹ ^ M) * ιB x
    rw [map_pow,map_inv₀]
  rw [← hval]
  exact integral.of_comp

#print axioms n6ScaledChartIntegral
end
end Q484.Projection
