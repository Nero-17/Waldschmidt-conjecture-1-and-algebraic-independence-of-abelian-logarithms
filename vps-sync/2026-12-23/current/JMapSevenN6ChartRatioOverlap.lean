import Q484.Projection.VeronesePull
import Q484.Projection.VeroneseGlue
import Q484.Projection.VeroneseExt
import Q484.Projection.VeroneseTransition
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
variable {K I : Type} [Field K] {g : ℕ} {Y : Scheme.{0}}
private theorem n6_cover_aux (f : Y ⟶ space I K) :
    (⨆ b : I, f ⁻¹ᵁ U K b) = ⊤ := by
  apply top_unique
  intro x _
  have h : f x ∈ ⨆ b : I, U K b := by rw [ProjectiveChart.cover]; trivial
  obtain ⟨b,hb⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨b,hb⟩

theorem n6_chart_ratio_overlap (X₀ : Over (Spec (.of K)))
    (e : X₀.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (v : Option (Fin g) → MvPolynomial I K) (hv : ∀ j, (v j).IsHomogeneous 1)
    (h0 : v none = X i)
    (D : Option (Fin g) → X₀.left.Opens)
    (hD : ∀ j, D j = e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j))
    (cover : ∀ x : X₀.left, ∃ j, x ∈ D j)
    (r : ∀ j, Option (Fin g) → Γ((D j).toScheme, ⊤))
    (ratioValue : ∀ j (T : Scheme.{0}) (t : T ⟶ (D j).toScheme)
        (b : I) (h : (t ≫ (D j).ι ≫ e) ⁻¹ᵁ U K b = ⊤) k,
      homValue (t ≫ (D j).ι ≫ e) b h (v j) * t.appTop (r j k) =
        homValue (t ≫ (D j).ι ≫ e) b h (v k))
    (m : ∀ j, (D j).toScheme ⟶ space (Option (Fin g)) K)
    (base : ∀ j, m j ≫ projection (Option (Fin g)) K = (D j).ι ≫ X₀.hom)
    (frame : ∀ j (T : Scheme.{0}) (t : T ⟶ (D j).toScheme),
      ∃ h : (t ≫ m j) ⁻¹ᵁ U K j = ⊤, ∀ k, coord (t ≫ m j) j h k = t.appTop (r j k)) :
    D none = e ⁻¹ᵁ U K i ∧ (∀ x : X₀.left, ∃ j, x ∈ D j) ∧
    (∀ j k, (D j).toScheme.basicOpen (r j k) = (D j).ι ⁻¹ᵁ D k) ∧
    (∀ j k, m j ⁻¹ᵁ U K k = (D j).ι ⁻¹ᵁ D k) ∧
    ∀ j k (T : Scheme.{0}) (t : T ⟶ (D j).toScheme) (u : T ⟶ (D k).toScheme),
      t ≫ (D j).ι = u ≫ (D k).ι →
      (∀ a, t.appTop (r j k) * u.appTop (r k a) = t.appTop (r j a)) ∧ t ≫ m j = u ≫ m k := by
  classical
  have basic (j) (T : Scheme.{0}) (t : T ⟶ (D j).toScheme)
      (b : I) (h : (t ≫ (D j).ι ≫ e) ⁻¹ᵁ U K b = ⊤) (k) :
      T.basicOpen (homValue (t ≫ (D j).ι ≫ e) b h (v k)) =
        t ⁻¹ᵁ ((D j).ι ⁻¹ᵁ D k) := by
    rw [hD k, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
    exact (pull_homogeneous_open _ b h _ (hv k)).symm
  have unit (j) (T : Scheme.{0}) (t : T ⟶ (D j).toScheme)
      (b : I) (h : (t ≫ (D j).ι ≫ e) ⁻¹ᵁ U K b = ⊤) :
      IsUnit (homValue (t ≫ (D j).ι ≫ e) b h (v j)) := by
    apply T.toRingedSpace.isUnit_of_isUnit_germ
    intro x hx
    apply (T.mem_basicOpen _ x hx).mp
    rw [basic, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
    trivial
  have locus (j k) : (D j).toScheme.basicOpen (r j k) = (D j).ι ⁻¹ᵁ D k := by
    apply Veronese.preimage_eq _ (n6_cover_aux ((D j).ι ≫ e))
    intro b
    let t := (((D j).ι ≫ e) ⁻¹ᵁ U K b).ι
    have h : (t ≫ (D j).ι ≫ e) ⁻¹ᵁ U K b = ⊤ := by
      exact Scheme.Opens.ι_preimage_self (((D j).ι ≫ e) ⁻¹ᵁ U K b)
    rw [Scheme.preimage_basicOpen_top]
    change _ = t ⁻¹ᵁ ((D j).ι ⁻¹ᵁ D k)
    rw [← basic j _ t b h k, ← ratioValue j _ t b h k, Scheme.basicOpen_mul,
      Scheme.basicOpen_of_isUnit _ (unit j _ t b h), top_inf_eq]
  have opens (j k) : m j ⁻¹ᵁ U K k = (D j).ι ⁻¹ᵁ D k := by
    obtain ⟨h,hc⟩ := frame j _ (𝟙 _)
    simp only [Category.id_comp] at h hc
    change m j ⁻¹ᵁ Proj.basicOpen (grading _ K) (X k) = _
    rw [pull_homogeneous_open _ j h _ (isHomogeneous_X K k)]
    change (D j).toScheme.basicOpen (homValue (m j) j h (X k)) = _
    rw [homValue_X, hc]
    simpa using locus j k
  refine ⟨by rw [hD, h0], cover, locus, opens, ?_⟩
  intro j k T t u he
  have trans (a) : t.appTop (r j k) * u.appTop (r k a) = t.appTop (r j a) := by
    apply Scheme.OpenCover.ext_elem _ _ (T.openCoverOfIsOpenCover _
      (n6_cover_aux (t ≫ (D j).ι ≫ e)))
    intro b
    let l := ((t ≫ (D j).ι ≫ e) ⁻¹ᵁ U K b).ι
    change l.appTop _ = l.appTop _
    rw [map_mul]
    have ht : ((l ≫ t) ≫ (D j).ι ≫ e) ⁻¹ᵁ U K b = ⊤ := by
      rw [Category.assoc]
      exact Scheme.Opens.ι_preimage_self ((t ≫ (D j).ι ≫ e) ⁻¹ᵁ U K b)
    have eq : (l ≫ t) ≫ (D j).ι ≫ e = (l ≫ u) ≫ (D k).ι ≫ e := by
      have hbase : t ≫ (D j).ι ≫ e = u ≫ (D k).ι ≫ e := by
        rw [← Category.assoc, he, Category.assoc]
      rw [Category.assoc, Category.assoc l u]
      exact congrArg (fun z => l ≫ z) hbase
    have hu : ((l ≫ u) ≫ (D k).ι ≫ e) ⁻¹ᵁ U K b = ⊤ := by rw [← eq]; exact ht
    have hku := ratioValue k _ (l ≫ u) b hu a
    have transport {S : Scheme.{0}} (p q : S ⟶ space I K) (ep : p = q)
        (hp : p ⁻¹ᵁ U K b = ⊤) (hq : q ⁻¹ᵁ U K b = ⊤) (F : MvPolynomial I K) :
        homValue q b hq F = homValue p b hp F := by subst q; rfl
    rw [transport _ _ eq ht hu (v k),transport _ _ eq ht hu (v a)] at hku
    change (l ≫ t).appTop (r j k) * (l ≫ u).appTop (r k a) = (l ≫ t).appTop (r j a)
    apply (unit j _ (l ≫ t) b ht).mul_left_cancel
    rw [← mul_assoc, ratioValue j _ _ b ht k, ratioValue j _ _ b ht a]
    exact hku
  refine ⟨trans,?_⟩
  obtain ⟨hj,hcj⟩ := frame j T t
  obtain ⟨hk,hck⟩ := frame k T u
  have ht : (t ≫ m j) ⁻¹ᵁ U K k = ⊤ := by
    rw [Scheme.Hom.comp_preimage, opens, ← Scheme.Hom.comp_preimage, he,
      Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
  refine coord_ext _ _ k ht hk ?_ ?_
  · rw [Category.assoc,Category.assoc,base,base,← Category.assoc,he,Category.assoc]
  intro a
  rw [hck, ← coord_transition _ k j ht hj a, hcj, ← trans a, ← hcj k,
    ← mul_assoc,coord_transition,coord_self,one_mul]
end
end Q484.Projection
