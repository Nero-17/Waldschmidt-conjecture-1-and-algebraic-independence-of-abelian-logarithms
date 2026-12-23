import JMapSevenN6OriginalTraceCoordinates
import Q484.Projection.ProjectiveChartRatio

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection
open ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

namespace InverseRep
variable {I K : Type} [Field K] {Y : Scheme.{0}}

private abbrev basic (a : MvPolynomial I K) := Proj.basicOpen (grading I K) a

private def fracM {a : MvPolynomial I K} (ha : a ∈ grading I K 1)
    {M : ℕ} {P : MvPolynomial I K} (hp : P ∈ grading I K M) : Away (grading I K) a :=
  Away.mk (grading I K) ha M P (by rw [smul_eq_mul,mul_one]; exact hp)

private theorem clearDen {a b d P : MvPolynomial I K} {M : ℕ}
    (ha : a ∈ grading I K 1) (hb : b ∈ grading I K 1)
    (hd : d = a*b) (hp : P ∈ grading I K M) :
    (awayMap (grading I K) hb hd (fracM ha hp)).val *
      algebraMap _ (Localization.Away d) (d^M) =
      algebraMap _ (Localization.Away d) (P*b^M) := by
  rw [fracM,awayMap_mk,Away.val_mk,Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec (Localization.Away d) (P*b^M)
    (⟨d^M,⟨M,rfl⟩⟩ : Submonoid.powers d)

private theorem transition {a b P : MvPolynomial I K} {M : ℕ}
    (ha : a ∈ grading I K 1) (hb : b ∈ grading I K 1) (hp : P ∈ grading I K M) :
    awayMap (grading I K) hb (show a*b = a*b from rfl) (fracM ha hp) =
      awayMap (grading I K) hb (show a*b = a*b from rfl) (fracM ha hb) ^ M *
      awayMap (grading I K) ha (mul_comm a b) (fracM hb hp) := by
  apply (ext_iff_val _ _).mpr
  rw [val_mul,val_pow]
  let A := algebraMap (MvPolynomial I K) (Localization.Away (a*b))
  have hu : IsUnit (A (a*b)) := IsLocalization.Away.algebraMap_isUnit _
  have ht := clearDen ha hb (show a*b = a*b from rfl) hb
  rw [pow_one,pow_one] at ht
  have hm : IsUnit (A ((a*b)^M)) := by rw [map_pow]; exact hu.pow M
  have htM : (awayMap (grading I K) hb (show a*b = a*b from rfl) (fracM ha hb)).val ^ M *
      A ((a*b)^M) = A ((b*b)^M) := by
    rw [map_pow,map_pow,← mul_pow,ht]
  apply (hm.mul hm).mul_right_cancel
  rw [← mul_assoc,clearDen ha hb rfl hp,mul_mul_mul_comm,
    clearDen hb ha (mul_comm a b) hp,htM,← map_mul A,← map_mul A]
  exact congrArg A (by simp only [mul_pow]; ring)

private def value (e : Y ⟶ space I K) (W : Y.Opens)
    {a : MvPolynomial I K} (ha : a ∈ grading I K 1) (hw : W ≤ e ⁻¹ᵁ basic a)
    {M : ℕ} {P : MvPolynomial I K} (hp : P ∈ grading I K M) : Γ(Y,W) :=
  e.appLE (basic a) W hw (Proj.awayToSection (grading I K) a (fracM ha hp))

private theorem restriction (e : Y ⟶ space I K) (W : Y.Opens)
    {a b d P : MvPolynomial I K} {M : ℕ}
    (ha : a ∈ grading I K 1) (hb : b ∈ grading I K 1) (hd : d = a*b)
    (hp : P ∈ grading I K M) (hw : W ≤ e ⁻¹ᵁ basic a) (ht : W ≤ e ⁻¹ᵁ basic d) :
    e.appLE (basic d) W ht (Proj.awayToSection (grading I K) d
      (awayMap (grading I K) hb hd (fracM ha hp))) = value e W ha hw hp := by
  have le : basic d ≤ basic a := Proj.basicOpen_mono _ _ _ ⟨_,hd⟩
  have eq : Proj.awayToSection (grading I K) d (awayMap (grading I K) hb hd (fracM ha hp)) =
      (space I K).presheaf.map (homOfLE le).op
        (Proj.awayToSection (grading I K) a (fracM ha hp)) :=
    ConcreteCategory.congr_hom (Proj.awayMap_awayToSection (grading I K) hb hd) _
  rw [eq]
  exact ConcreteCategory.congr_hom (e.map_appLE ht (homOfLE le).op) _

private theorem compareRep (e : Y ⟶ space I K) (W : Y.Opens)
    {a b P : MvPolynomial I K} {M : ℕ}
    (ha : a ∈ grading I K 1) (hb : b ∈ grading I K 1) (hp : P ∈ grading I K M)
    (h₀ : W ≤ e ⁻¹ᵁ basic a) (h₁ : W ≤ e ⁻¹ᵁ basic b) :
    value e W ha h₀ hp = value e W ha h₀ hb ^ M * value e W hb h₁ hp := by
  have ht : W ≤ e ⁻¹ᵁ basic (a*b) := by
    unfold basic
    rw [Proj.basicOpen_mul,Scheme.Hom.preimage_inf]
    exact le_inf h₀ h₁
  let F := (e.appLE (basic (a*b)) W ht).hom.comp
    (Proj.awayToSection (grading I K) (a*b)).hom
  have h := congrArg F (transition ha hb hp)
  rw [map_mul F,map_pow F] at h
  dsimp only [F,RingHom.comp_apply] at h
  rw [← restriction e W ha hb rfl hp h₀ ht,← restriction e W ha hb rfl hb h₀ ht,
    ← restriction e W hb ha (mul_comm a b) hp h₁ ht]
  exact h

private theorem original (e : Y ⟶ space I K) (i : I) (W : Y.Opens)
    (hw : W ≤ e ⁻¹ᵁ U K i) {P : MvPolynomial I K} {M : ℕ} (hp : P ∈ grading I K M) :
    value e W (degree_X K i) hw hp =
      e.appLE (U K i) W hw (chartEquiv K i (specialize K i P)) := by
  let z := fracM (degree_X K i) hp
  have hz : specializeLoc K i (forgetDegree K i z) = specialize K i P :=
    specializeLoc_mk K i M P _
  rw [← hz]
  change e.appLE _ W hw (sectionEquiv K i z) =
    e.appLE _ W hw (sectionEquiv K i (ProjectiveChart.homogenize K i
      (specializeLoc K i (forgetDegree K i z))))
  rw [homogenize_specialize]

private theorem restrictTransport {V U' W : Y.Opens} (first : V = U')
    (h : W ≤ V) (s : Γ(Y,U')) :
    Y.presheaf.map (homOfLE h).op ((n6NoneTransport first).symm s) =
      Y.presheaf.map (homOfLE (h.trans first.le)).op s := by
  subst U'
  rfl

private theorem inverseProduct {B : Type*} [CommRing B] (r t x u : B) (M : ℕ)
    (h : r*t = 1) (eq : x = t^M*u) : u = r^M*x := by
  rw [eq,← mul_assoc,← mul_pow,h,one_pow,one_mul]

end InverseRep

theorem n6HomogeneousInverseRepresentative {I K : Type} [Field K] {g : ℕ}
    (Y : Over (Spec (.of K))) (e : Y.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = Y.hom) (i : I)
    (v : Option (Fin g) → MvPolynomial I K) (hv : ∀ j, v j ∈ grading I K 1)
    (h0 : v none = X i) (π : Y.left ⟶ space (Option (Fin g)) K)
    (pre : ∀ j, π ⁻¹ᵁ U K j = e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j))
    (first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i)
    (pull : ∀ p : MvPolynomial {j : Option (Fin g) // j ≠ none} K,
      n6NoneTransport first (π.app (U K none) (chartEquiv K none p)) =
      e.app (U K i) (chartEquiv K i (eval₂Hom C
        (fun j : {j : Option (Fin g) // j ≠ none} => specialize K i (v j.val)) p)))
    (M : ℕ) (P : MvPolynomial I K) (hp : P.IsHomogeneous M) :
    let W := fun j : Option (Fin g) => π ⁻¹ᵁ U K j
    let x := (n6NoneTransport first).symm
      (e.app (U K i) (chartEquiv K i (specialize K i P)))
    ∀ j : Option (Fin g), j ≠ none →
      let r := π.app (U K j) (sectionEquiv K j (ratio K j none))
      let res₀ := Y.left.presheaf.map (homOfLE (inf_le_left : W none ⊓ W j ≤ W none)).op
      let resj := Y.left.presheaf.map (homOfLE (inf_le_right : W none ⊓ W j ≤ W j)).op
      ∃ u : Γ(Y.left,W j), resj u = (resj r)^M * res₀ x := by
  intro W x j hj r res₀ resj
  let V := W none ⊓ W j
  have hl : V ≤ W none := inf_le_left
  have hr : V ≤ W j := inf_le_right
  have hi := hl.trans first.le
  have hj' := hr.trans (pre j).le
  have hP : P ∈ grading I K M := hp
  let u := InverseRep.value e (W j) (hv j) (pre j).le hP
  let t := π.app (U K none) (sectionEquiv K none (ratio K none j))
  have inv : resj r * res₀ t = 1 := by
    have hov : V ≤ π ⁻¹ᵁ overlap K j none := by
      rw [overlap_eq, Scheme.Hom.preimage_inf]
      exact le_inf hr hl
    have pullRatio (a b : Option (Fin g))
        (hab : (X j * X none : MvPolynomial (Option (Fin g)) K) = X a * X b)
        (ha : V ≤ π ⁻¹ᵁ U K a) (k : Option (Fin g)) :
        π.appLE (overlap K j none) V hov (ratioRes K j none a b hab k) =
          π.appLE (U K a) V ha (sectionEquiv K a (ratio K a k)) :=
      ConcreteCategory.congr_hom
        (π.map_appLE hov (homOfLE (overlap_le K j none a b hab)).op)
        (sectionEquiv K a (ratio K a k))
    have eqn := congrArg (fun z => π.appLE (overlap K j none) V hov z)
      (ratio_transition K j none j)
    dsimp only at eqn
    rw [map_mul, pullRatio j none rfl hr, pullRatio j none rfl hr,
      pullRatio none j (mul_comm _ _) hl, ratio_diag, map_one, map_one] at eqn
    exact eqn.symm
  have ht : n6NoneTransport first t =
      e.app (U K i) (chartEquiv K i (specialize K i (v j))) := by
    have h := pull (X ⟨j,hj⟩)
    rw [chartEquiv_X,eval₂Hom_X'] at h
    exact h
  have tx : res₀ t = InverseRep.value e V (degree_X K i) hi (hv j) := by
    rw [InverseRep.original]
    have h := InverseRep.restrictTransport first hl
      (e.app (U K i) (chartEquiv K i (specialize K i (v j))))
    have back := congrArg (n6NoneTransport first).symm ht
    rw [RingEquiv.symm_apply_apply] at back
    exact (congrArg res₀ back).trans h
  have xx : res₀ x = InverseRep.value e V (degree_X K i) hi hP := by
    rw [InverseRep.original]
    exact InverseRep.restrictTransport first hl _
  have ux : resj u = InverseRep.value e V (hv j) hj' hP :=
    ConcreteCategory.congr_hom (e.appLE_map (pre j).le (homOfLE hr).op)
      (Proj.awayToSection (grading I K) (v j) (InverseRep.fracM (hv j) hP))
  refine ⟨u,InverseRep.inverseProduct _ _ _ _ M inv ?_⟩
  rw [xx,tx,ux]
  exact InverseRep.compareRep e V (degree_X K i) (hv j) hP hi hj'

#print axioms n6HomogeneousInverseRepresentative
end
end Q484.Projection
