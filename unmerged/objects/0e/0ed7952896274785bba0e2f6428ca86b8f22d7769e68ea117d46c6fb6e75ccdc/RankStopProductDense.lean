import Q484.HeightFull.RankStopProduct
import Q484.HeightFull.ActionKummerEnd
import Q484.HeightFull.ActionPureCM

namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height
open CategoryTheory CategoryTheory.Limits Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] (A P : AbelianVariety K)
  {I : Type} [Fintype I] [DecidableEq I] (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
  (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))

theorem rankStopProductEnd (R : P.points)
    (ind : markedEndIndependent A (rankStopPowerEquiv A P π h (P.extend L R)))
    (g : P.pointsOver L →+ P.pointsOver L) (u : P.variety ⟶ P.variety)
    (hu : ∀ y, (g y).toMul = y.toMul ≫ u) (kill : g (P.extend L R) = 0) : g = 0 := by
  let e := rankStopPowerEquiv (L:=L) A P π h
  let inc := fun i => Fan.IsLimit.lift h (fun j => if i = j then 𝟙 A.variety else 1)
  have incl (i : I) (y : A.pointsOver L) : (e.symm (Pi.single i y)).toMul = y.toMul ≫ inc i := by
    change Fan.IsLimit.lift h (fun j => ((Pi.single i y : I → A.pointsOver L) j).toMul) =
      y.toMul ≫ Fan.IsLimit.lift h (fun j => if i = j then 𝟙 A.variety else 1)
    apply Fan.IsLimit.hom_ext h
    intro j
    rw [Category.assoc,Fan.IsLimit.fac,Fan.IsLimit.fac]
    by_cases hij : i = j
    · subst j
      simp
    · rw [if_neg hij,Pi.single_eq_of_ne (Ne.symm hij),MonObj.comp_one]
      rfl
  have proj (x : P.pointsOver L) (i : I) : (e x i).toMul = x.toMul ≫ π i := rfl
  apply AddMonoidHom.ext
  intro a
  change g a = 0
  apply e.injective
  rw [map_zero]
  funext j
  let d : (I → A.pointsOver L) →+ A.pointsOver L :=
    (Pi.evalAddMonoidHom _ j).comp (e.toAddMonoidHom.comp (g.comp e.symm.toAddMonoidHom))
  let single : I → A.pointsOver L →+ (I → A.pointsOver L) := fun i =>
    { toFun := fun y => Pi.single i y
      map_zero' := by simp
      map_add' := fun y z => by ext k; by_cases hk : k = i <;> simp [hk] }
  let D := fun i => d.comp (single i)
  have sum (x : P.pointsOver L) : ∑ i, D i (e x i) = e (g x) j := by
    change ∑ i, d (Pi.single i (e x i)) = _
    have sum_eq : (∑ i, Pi.single i (e x i) : I → A.pointsOver L) = e x := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    rw [← map_sum,sum_eq]
    change e (g (e.symm (e x))) j = _
    rw [e.symm_apply_apply]
  have hD : ∀ i, D i = 0 := by
    apply ind D
    · intro i
      refine ⟨inc i ≫ u ≫ π j, fun y => ?_⟩
      change (e (g (e.symm (Pi.single i y))) j).toMul = _
      rw [proj,hu,incl,Category.assoc,Category.assoc]
    · change ∑ i, D i (e (P.extend L R) i) = 0
      rw [sum,kill,map_zero]
      rfl
  rw [← sum]
  simp [hD]


theorem rankStopProductDense [DecidableEq K] [DecidableEq L]
    (x : I → A.points) (W : WeierstrassCurve.Affine K) (marks : I → W.Point)
    (identify : A.pointsOver L ≃+ Point (W.baseChange L))
    (base : ∀ i, identify (A.extend L (x i)) = weierstrassBasePoint W L (marks i))
    (ind : LinearIndependent ℤ marks)
    (classification :
      (∀ (d : A.pointsOver L →+ A.pointsOver L) (u : A.variety ⟶ A.variety),
        (∀ y, (d y).toMul = y.toMul ≫ u) → ∃ n : ℤ, ∀ y, d y = n • y) ∨
      ∃ (θ conjugation : Point (W.baseChange L) →+ Point (W.baseChange L)) (t d : ℤ), t^2 - 4*d ≠ 0 ∧
        (∀ y, θ (θ y) = t • θ y - d • y) ∧
        (∀ i, conjugation (weierstrassBasePoint W L (marks i)) = weierstrassBasePoint W L (marks i)) ∧
        (∀ y, conjugation (θ y) = t • conjugation y - θ (conjugation y)) ∧
        ∀ (f : A.pointsOver L →+ A.pointsOver L) (u : A.variety ⟶ A.variety),
          (∀ y, (f y).toMul = y.toMul ≫ u) →
          ∃ a c : ℤ, ∀ y, identify (f y) = a • identify y + c • θ (identify y))
    (detect : ∀ R : P.points, ¬ DenseRange (fun n : ℤ => pointSupport P.variety (n • R).toMul) →
      ∃ (g : P.pointsOver L →+ P.pointsOver L) (u : P.variety ⟶ P.variety),
        g ≠ 0 ∧ (∀ y, (g y).toMul = y.toMul ≫ u) ∧ g (P.extend L R) = 0) :
    let R : P.points := Additive.ofMul (Fan.IsLimit.lift h (fun i => (x i).toMul))
    DenseRange (fun n : ℤ => pointSupport P.variety (n • R).toMul) := by
  intro R
  by_contra hn
  obtain ⟨g,u,ne,hu,kill⟩ := detect R hn
  apply ne
  refine rankStopProductEnd A P π h R ?_ g u hu kill
  let y := rankStopPowerEquiv A P π h (P.extend L R)
  have hb : ∀ i, identify (y i) = weierstrassBasePoint W L (marks i) := by
    intro i
    refine Eq.trans (congrArg identify ?_) (base i)
    apply Additive.toMul.injective
    change (fieldPointArrow K L ≫ Fan.IsLimit.lift h (fun i => (x i).toMul)) ≫ π i =
      fieldPointArrow K L ≫ (x i).toMul
    rw [Category.assoc]
    exact congrArg (fun t => fieldPointArrow K L ≫ t) (Fan.IsLimit.fac h (fun j => (x j).toMul) i)
  rcases classification with nonCM | ⟨θ,c,t,d,disc,norm,fixed,conj,cm⟩
  · exact markedEndIndependent_of_nonCM W marks ind A identify y hb nonCM
  · exact markedEndIndependent_of_CM W marks ind A identify y hb θ c t d disc norm
      (fun i => by rw [hb]; exact fixed i) conj cm

#print axioms rankStopProductDense
end Q484.HeightFull
