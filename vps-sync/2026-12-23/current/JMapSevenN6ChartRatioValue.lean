import JMapSevenN6ChartLocalLinearRatios
import Q484.Projection.VeroneseCoordinates

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection
open ProjectiveChart Veronese
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 5000000

variable {I K : Type} [Field K] {T Y : Scheme.{0}}
private abbrev bo6 (a : MvPolynomial I K) := Proj.basicOpen (grading I K) a
private def frac6 {a c : MvPolynomial I K} (ha : a ∈ grading I K 1)
    (hc : c ∈ grading I K 1) : Away (grading I K) a :=
  Away.mk (grading I K) ha 1 c (by simpa using hc)

private theorem clear6 {a b c x : MvPolynomial I K}
    (ha : a ∈ grading I K 1) (hb : b ∈ grading I K 1)
    (hc : c ∈ grading I K 1) (hx : x = a*b) :
    (awayMap (grading I K) hb hx (frac6 ha hc)).val *
      algebraMap _ (Localization.Away x) x =
      algebraMap _ (Localization.Away x) (c*b) := by
  have H : (awayMap (grading I K) hb hx (frac6 ha hc)).val *
      algebraMap _ (Localization.Away x) (x^1) =
      algebraMap _ (Localization.Away x) (c*b^1) := by
    rw [frac6, awayMap_mk, Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec (Localization.Away x) (c*b^1)
      (⟨x^1,⟨1,rfl⟩⟩ : Submonoid.powers x)
  simpa only [pow_one] using H

private theorem mul6 {a b c : MvPolynomial I K}
    (ha : a ∈ grading I K 1) (hb : b ∈ grading I K 1) (hc : c ∈ grading I K 1) :
    awayMap (grading I K) hb (show a*b = a*b from rfl) (frac6 ha hc) =
      awayMap (grading I K) hb (show a*b = a*b from rfl) (frac6 ha hb) *
      awayMap (grading I K) ha (mul_comm a b) (frac6 hb hc) := by
  apply (ext_iff_val _ _).mpr
  rw [val_mul]
  let A := algebraMap (MvPolynomial I K) (Localization.Away (a*b))
  have hu : IsUnit (A (a*b)) := IsLocalization.Away.algebraMap_isUnit _
  apply (hu.pow 2).mul_right_cancel
  rw [pow_two, ← mul_assoc, clear6 ha hb hc rfl, mul_mul_mul_comm,
    clear6 ha hb hb rfl, clear6 hb ha hc (mul_comm a b),
    ← map_mul A, ← map_mul A]
  exact congrArg A (by ac_rfl)

private def val6 (u : T ⟶ space I K) {a c : MvPolynomial I K}
    (ha : a ∈ grading I K 1) (hc : c ∈ grading I K 1)
    (h : ⊤ ≤ u ⁻¹ᵁ bo6 a) : Γ(T,⊤) :=
  u.appLE (bo6 a) ⊤ h (Proj.awayToSection (grading I K) a (frac6 ha hc))

private theorem restrict6 (u : T ⟶ space I K) {a b c x : MvPolynomial I K}
    (ha : a ∈ grading I K 1) (hb : b ∈ grading I K 1) (hc : c ∈ grading I K 1)
    (hx : x = a*b) (h : ⊤ ≤ u ⁻¹ᵁ bo6 a) (ht : ⊤ ≤ u ⁻¹ᵁ bo6 x) :
    u.appLE (bo6 x) ⊤ ht (Proj.awayToSection (grading I K) x
      (awayMap (grading I K) hb hx (frac6 ha hc))) = val6 u ha hc h := by
  have le : bo6 x ≤ bo6 a := Proj.basicOpen_mono _ _ _ ⟨_,hx⟩
  have eq : Proj.awayToSection (grading I K) x (awayMap (grading I K) hb hx (frac6 ha hc)) =
      (space I K).presheaf.map (homOfLE le).op
        (Proj.awayToSection (grading I K) a (frac6 ha hc)) :=
    ConcreteCategory.congr_hom (Proj.awayMap_awayToSection (grading I K) hb hx) _
  rw [eq]
  exact ConcreteCategory.congr_hom (u.map_appLE ht (homOfLE le).op) _

private theorem hom6 (u : T ⟶ space I K) (i : I) (h : u ⁻¹ᵁ U K i = ⊤)
    {c : MvPolynomial I K} (hc : c ∈ grading I K 1) :
    homValue u i h c = val6 u (degree_X K i) hc h.ge := by
  let z := frac6 (degree_X K i) hc
  have hz : specializeLoc K i (forgetDegree K i z) = specialize K i c :=
    specializeLoc_mk K i 1 c _
  unfold homValue
  rw [← hz]
  change pull u i h (sectionEquiv K i (ProjectiveChart.homogenize K i
    (specializeLoc K i (forgetDegree K i z)))) = pull u i h (sectionEquiv K i z)
  rw [homogenize_specialize]

private theorem pull6 {Z : Scheme.{0}} (t : T ⟶ Y) (m : Y ⟶ Z) (V : Z.Opens)
    (h : ⊤ ≤ m ⁻¹ᵁ V) (ht : ⊤ ≤ (t ≫ m) ⁻¹ᵁ V) (s : Γ(Z,V)) :
    (t ≫ m).appLE V ⊤ ht s = t.appTop (m.appLE V ⊤ h s) := by
  have he := Scheme.Hom.appLE_comp_appLE t m V ⊤ ⊤ h (by rw [Scheme.Hom.preimage_top])
  have ht' : t.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) = t.appTop :=
    Scheme.Hom.appLE_eq_app t (U := ⊤)
  rw [ht'] at he
  exact ConcreteCategory.congr_hom he.symm s

private theorem ratio6 (u : T ⟶ space I K) (i : I) (h : u ⁻¹ᵁ U K i = ⊤)
    {b c : MvPolynomial I K} (hb : b ∈ grading I K 1) (hc : c ∈ grading I K 1)
    (ht : ⊤ ≤ u ⁻¹ᵁ bo6 b) :
    homValue u i h b * val6 u hb hc ht = homValue u i h c := by
  have hv : ⊤ ≤ u ⁻¹ᵁ bo6 (X i * b) := by
    unfold bo6
    rw [Proj.basicOpen_mul]
    intro x hx
    exact ⟨h.ge hx,ht hx⟩
  let F := (u.appLE (bo6 (X i * b)) ⊤ hv).hom.comp
    (Proj.awayToSection (grading I K) (X i * b)).hom
  have H := congrArg F (mul6 (degree_X K i) hb hc)
  rw [map_mul F] at H
  dsimp only [F,RingHom.comp_apply] at H
  rw [hom6 u i h hb, hom6 u i h hc,
    ← restrict6 u (degree_X K i) hb hb rfl h.ge hv,
    ← restrict6 u hb (degree_X K i) hc (mul_comm _ _) ht hv,
    ← restrict6 u (degree_X K i) hb hc rfl h.ge hv]
  exact H.symm

theorem n6_chart_ratio_value {g : ℕ} (e : Y ⟶ space I K) [IsClosedImmersion e]
    (v : Option (Fin g) → MvPolynomial I K) (hv : ∀ k, v k ∈ grading I K 1) :
    let D := fun j => e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)
    let r := fun j k => (D j).ι.appLE (D j) ⊤ (D j).ι_preimage_self.ge
      (n6LocalRatio e (v j) (v k) (hv j) (hv k))
    (∀ j (T : Scheme.{0}) (t : T ⟶ (D j).toScheme)
        (b : I) (h : (t ≫ (D j).ι ≫ e) ⁻¹ᵁ U K b = ⊤) k,
      homValue (t ≫ (D j).ι ≫ e) b h (v j) * t.appTop (r j k) =
        homValue (t ≫ (D j).ι ≫ e) b h (v k)) ∧
    ∃ f : ∀ j, (D j).toScheme ⟶ (U K j).toScheme,
      let m := fun j => f j ≫ (U K j).ι
      (∀ j, m j ≫ projection _ K = (D j).ι ≫ e ≫ projection _ K) ∧
      ∀ j (T : Scheme.{0}) (t : T ⟶ (D j).toScheme),
        ∃ h : (t ≫ m j) ⁻¹ᵁ U K j = ⊤,
          ∀ k, coord (t ≫ m j) j h k = t.appTop (r j k) := by
  intro D r
  constructor
  · intro j T t b h k
    have hD : ⊤ ≤ ((D j).ι ≫ e) ⁻¹ᵁ bo6 (v j) := (D j).ι_preimage_self.ge
    have ht : ⊤ ≤ (t ≫ (D j).ι ≫ e) ⁻¹ᵁ bo6 (v j) := by
      rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
      change ⊤ ≤ t ⁻¹ᵁ ((D j).ι ⁻¹ᵁ D j)
      rw [Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
    have eq := ratio6 (t ≫ (D j).ι ≫ e) b h (hv j) (hv k) ht
    unfold val6 at eq
    rw [pull6 t ((D j).ι ≫ e) _ hD ht, Scheme.Hom.comp_appLE (D j).ι e] at eq
    exact eq
  · choose f base coords using fun j => (n6LocalLinearRatios e j v hv).2
    refine ⟨f,?_⟩
    intro m
    refine ⟨fun j => ?_,?_⟩
    · simpa only [m, Category.assoc] using base j
    intro j T t
    have hj : m j ⁻¹ᵁ U K j = ⊤ := by
      unfold m
      rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
    have ht : (t ≫ m j) ⁻¹ᵁ U K j = ⊤ := by
      rw [Scheme.Hom.comp_preimage, hj, Scheme.Hom.preimage_top]
    refine ⟨ht,fun k => ?_⟩
    exact (pull6 t (m j) (U K j) hj.ge ht.ge (sectionEquiv K j (ratio K j k))).trans
      (congrArg (fun x => t.appTop x) (coords j k))

end
end Q484.Projection
