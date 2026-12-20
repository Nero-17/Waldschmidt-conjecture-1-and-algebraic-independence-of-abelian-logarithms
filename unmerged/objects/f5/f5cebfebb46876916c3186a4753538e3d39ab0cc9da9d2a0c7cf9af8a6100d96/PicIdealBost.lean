import Q484.HeightFull.ActionJinFM

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Geometry.VectorExtension
open scoped CategoryTheory.MonObj
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [CharZero K] {a b : K}

/-- Bost 5.2.3 (5.8) in coordinates for a curve with one-dimensional dual.
The three clauses are realization, covariance and lifting a matching class. -/
def PicIdealBostOne (B : AbelianVariety K) : Prop :=
  ∃ cl : ∀ E : VectorExtension B, (Fin 1 → K) →ₗ[K] E.kernelCoordinates,
    (∀ (n : ℕ) (c : (Fin 1 → K) →ₗ[K] (Fin n → K)), ∃ (E : VectorExtension B)
      (j : (Fin n → K) ≃ₗ[K] E.kernelCoordinates), cl E = j.toLinearMap.comp c) ∧
    (∀ (E F : VectorExtension B) (f : arrows E F), (arrowKernel f).comp (cl E) = cl F) ∧
    ∀ (E F : VectorExtension B) (u : E.kernelCoordinates →ₗ[K] F.kernelCoordinates),
      u.comp (cl E) = cl F → ∃ f : arrows E F, arrowKernel f = u

theorem picIdealBostFM (jin : ActionJinModel a b)
    (bost : ∀ (B : AbelianVariety K) (e : jin.X ≅ B.variety),
      IsMonHom e.hom → IsMonHom e.inv → PicIdealBostOne B) : ActionJinFM jin := by
  classical
  intro B e he hi
  obtain ⟨cl,realize,compat,bring⟩ := bost B e he hi
  obtain ⟨E,j,hj⟩ := realize 1 LinearMap.id
  have hj' : cl E = j.toLinearMap := by simpa using hj
  have hu : E.universal := by
    apply universal_of_unique_pushout
    intro F
    obtain ⟨u,h⟩ := unique_classMap_of_equiv cl E F j hj'
    refine ⟨u.val,bring E F u.val u.property,?_⟩
    rintro v ⟨f,rfl⟩
    exact congrArg Subtype.val (h ⟨arrowKernel f,compat E F f⟩)
  refine ⟨E,?_,?_⟩
  · simpa only [kernelCoordinates, Module.finrank_pi, Fintype.card_fin] using j.finrank_eq.symm
  intro D
  let c := fun Q : ActionFMRep D => Q.basis.symm.toLinearMap.comp (cl Q.extn)
  have same : ∀ Q R : ActionFMRep D, actionFMRel Q R → c Q = c R := by
    rintro Q R ⟨g,hg⟩
    apply LinearMap.ext
    intro x
    change Q.basis.symm (cl Q.extn x) = R.basis.symm (cl R.extn x)
    rw [← compat _ _ g, LinearMap.comp_apply]
    apply R.basis.injective
    rw [LinearEquiv.apply_symm_apply, ← hg, LinearEquiv.apply_symm_apply]
  let u₀ := (cl D).comp j.symm.toLinearMap
  have pick (u : E.kernelCoordinates →ₗ[K] D.kernelCoordinates) :
      ∃ Q : ActionFMRep D, cl Q.extn = Q.basis.toLinearMap.comp (u.comp j.toLinearMap) ∧
        (u = u₀ → Q = actionFMTarget D) := by
    by_cases h : u = u₀
    · subst u
      refine ⟨actionFMTarget D,?_,fun _ => rfl⟩
      apply LinearMap.ext
      intro x
      change cl D x = cl D (j.symm (j x))
      rw [LinearEquiv.symm_apply_apply]
    obtain ⟨F,i,him⟩ := realize D.degree (u.comp j.toLinearMap)
    exact ⟨⟨F,i⟩,him,fun eq => (h eq).elim⟩
  choose P hP hp using pick
  refine ⟨P,?_,?_,?_⟩
  · intro u
    obtain ⟨q,hq⟩ := bring E (P u).extn ((P u).basis.toLinearMap.comp u) (by
      rw [hj', hP u]; rfl)
    refine ⟨q,fun x => LinearMap.congr_fun hq x,?_⟩
    intro Q f hf
    obtain ⟨g,hg⟩ := bring (P u).extn Q.extn
      (Q.basis.toLinearMap.comp (P u).basis.symm.toLinearMap) (by
        rw [hP u, ← compat _ _ f, hj']
        apply LinearMap.ext
        intro x
        change Q.basis ((P u).basis.symm ((P u).basis (u (j x)))) = arrowKernel f (j x)
        rw [LinearEquiv.symm_apply_apply, hf])
    refine ⟨g,?_,fun y => ?_⟩
    · letI := q.property.1
      letI := g.property.1
      letI := f.property.1
      obtain ⟨w,_,unique⟩ := hu Q.extn
      exact (unique (q.val ≫ g.val) ⟨by rw [Category.assoc,g.property.2,q.property.2],
        fun _ x y => MonObj.mul_comp x.toMul y.toMul (q.val ≫ g.val)⟩).trans
          (unique f.val ⟨f.property.2,fun _ x y => MonObj.mul_comp x.toMul y.toMul f.val⟩).symm
    · rw [hg]
      change Q.basis ((P u).basis.symm ((P u).basis y)) = Q.basis y
      rw [LinearEquiv.symm_apply_apply]
  · refine ⟨u₀,?_⟩
    rw [hp u₀ rfl]
    let g : arrows D D := ⟨𝟙 _,inferInstance,Category.id_comp _⟩
    refine ⟨g,show IsIso (𝟙 D.total) by infer_instance,?_⟩
    intro x
    letI := g.property.1
    have h : (D.kernelPoint (arrowKernel g x)).toMul = (D.kernelPoint x).toMul := by
      rw [show (D.kernelPoint (arrowKernel g x)).toMul = (D.kernelPoint x).toMul ≫ g.val from
        D.kernelLinearMap_spec D g.val g.property.2 x]
      exact Category.comp_id _
    have eq := D.faithful (fieldSource K) (Additive.toMul.injective h)
    change arrowKernel g x = x
    funext i
    exact (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.injective (congrFun eq i)
  · intro u v huv
    have eq : c (P u) = c (P v) := congrArg (Quot.lift c same) huv
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun eq (j.symm x)
    change (P u).basis.symm (cl (P u).extn (j.symm x)) =
      (P v).basis.symm (cl (P v).extn (j.symm x)) at hx
    rw [hP u, hP v] at hx
    simpa using hx

#print axioms picIdealBostFM
end Q484.HeightFull
