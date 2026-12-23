import Q484.Projection.VeronesePull
import Q484.Projection.VeroneseGlue
import Q484.Projection.VeroneseExt
import Q484.Projection.VeroneseTransition

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Conditional on the local normalized frames of the chosen linear system.
The ratio functions are the section values in these frames. Their overlap
law identifies both the transition functions and all coordinate sections.
The construction of these local data from the original bundle remains separate. -/
theorem n6_glue_linear_system {K : Type} [Field K] {g : ℕ}
    (X : Over (Spec (.of K))) {S : Type*} (zero : S → Set X.left)
    (h : S) (v : Option (Fin g) → S) (hv : v none = h)
    (covering : ∀ x : X.left, ∃ j, x ∉ zero (v j))
    (D : S → X.left.Opens) (hD : ∀ s x, x ∈ D s ↔ x ∉ zero s)
    (localMap : ∀ i, (D (v i)).toScheme ⟶ space (Option (Fin g)) K)
    (base : ∀ i, localMap i ≫ projection (Option (Fin g)) K = (D (v i)).ι ≫ X.hom)
    (opens : ∀ i j, localMap i ⁻¹ᵁ U K j = (D (v i)).ι ⁻¹ᵁ D (v j))
    (value : ∀ i (T : Scheme.{0}), (T ⟶ (D (v i)).toScheme) → Option (Fin g) → Γ(T, ⊤))
    (frame : ∀ i (T : Scheme.{0}) (t : T ⟶ (D (v i)).toScheme)
      (hi : (t ≫ localMap i) ⁻¹ᵁ U K i = ⊤) k,
      coord (t ≫ localMap i) i hi k = value i T t k)
    (transition : ∀ i j (T : Scheme.{0}) (t : T ⟶ (D (v i)).toScheme)
      (u : T ⟶ (D (v j)).toScheme), t ≫ (D (v i)).ι = u ≫ (D (v j)).ι →
      ∀ k, value i T t j * value j T u k = value i T t k) :
    ∃ π : X.left ⟶ space (Option (Fin g)) K,
      π ≫ projection (Option (Fin g)) K = X.hom ∧
      (∀ i, π ⁻¹ᵁ U K i = D (v i)) ∧ π ⁻¹ᵁ U K none = D h ∧
      (∀ i, (D (v i)).ι ≫ π = localMap i) ∧
      ∀ i (T : Scheme.{0}) (t : T ⟶ (D (v i)).toScheme),
        ∃ hi : (t ≫ (D (v i)).ι ≫ π) ⁻¹ᵁ U K i = ⊤,
          ∀ k, coord (t ≫ (D (v i)).ι ≫ π) i hi k = value i T t k := by
  have cov : (⨆ i, D (v i)) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := covering x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, (hD _ _).mpr hi⟩
  have chart (i) (T : Scheme.{0}) (t : T ⟶ (D (v i)).toScheme) :
      (t ≫ localMap i) ⁻¹ᵁ U K i = ⊤ := by
    rw [Scheme.Hom.comp_preimage, opens, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
  obtain ⟨π, hp⟩ := Veronese.glue (fun i => D (v i)) cov localMap (by
    intro i j T t u he
    have hj : (t ≫ localMap i) ⁻¹ᵁ U K j = ⊤ := by
      rw [Scheme.Hom.comp_preimage, opens, ← Scheme.Hom.comp_preimage, he,
        Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
    refine coord_ext _ _ j hj (chart j T u) ?_ ?_
    · rw [Category.assoc, Category.assoc, base, base, ← Category.assoc, he, Category.assoc]
    · intro k
      rw [frame j T u]
      have ht := transition i j T t u he k
      rw [← frame i T t (chart i T t) j, ← frame i T t (chart i T t) k] at ht
      calc
        _ = coord (t ≫ localMap i) j hj i * coord (t ≫ localMap i) i (chart i T t) k :=
          (coord_transition _ j i hj (chart i T t) k).symm
        _ = _ := by
          rw [← ht, ← mul_assoc, coord_transition, coord_self, one_mul])
  have pre (j) : π ⁻¹ᵁ U K j = D (v j) := by
    symm
    apply Veronese.preimage_eq (fun i => D (v i)) cov
    intro i
    rw [hp, opens]
  refine ⟨π, Veronese.hom_ext (fun i => D (v i)) cov _ _ ?_, pre, by rw [pre, hv], hp, ?_⟩
  · intro i
    rw [← Category.assoc, hp, base]
  · intro i T t
    rw [hp]
    exact ⟨chart i T t, frame i T t (chart i T t)⟩
end Q484.Projection

open CategoryTheory AlgebraicGeometry MvPolynomial Opposite
namespace Q484.Projection
open ProjectiveChart Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2500000

private theorem n6_local_chart {K J : Type} [Field K] (Y : Scheme.{0})
    (p : Y ⟶ Spec (.of K)) (j : J) (r : J → Γ(Y, ⊤)) (diag : r j = 1) :
    ∃ m : Y ⟶ space J K, m ≫ projection J K = p ∧
      (∀ k, m ⁻¹ᵁ U K k = Y.basicOpen (r k)) ∧
      ∀ (T : Scheme.{0}) (t : T ⟶ Y) (ht : (t ≫ m) ⁻¹ᵁ U K j = ⊤) k,
        coord (t ≫ m) j ht k = t.appTop (r k) := by
  classical
  let c := (Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop
  let ev : poly K j →+* Γ(Y, ⊤) := eval₂Hom c.hom (fun k => r k.val)
  let a := CommRingCat.ofHom (ev.comp (chartEquiv K j).symm.toRingHom)
  let m := Y.toSpecΓ ≫ Spec.map a ≫ (affine_U K j).isoSpec.inv ≫ (U K j).ι
  have hm : m ⁻¹ᵁ U K j = ⊤ := by
    simp only [m, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
  have ha : CommRingCat.ofHom (pull m j hm) = a := by
    have eq := pull_factor m j hm
    have h1 : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (pull m j hm)) =
        Y.toSpecΓ ≫ Spec.map a := by
      apply (cancel_mono ((affine_U K j).isoSpec.inv ≫ (U K j).ι)).mp
      rw [Category.assoc, Category.assoc]
      exact eq
    exact (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := Y)
      (CommRingCat.ofHom (pull m j hm))).symm.trans
        ((congrArg (fun z : Y ⟶ Spec Γ(space J K, U K j) =>
          (Scheme.ΓSpecIso Γ(space J K, U K j)).inv ≫ z.appTop) h1).trans
            (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := Y) a))
  have hc (k : J) : coord m j hm k = r k := by
    by_cases hk : k = j
    · subst k
      rw [coord_self, diag]
    let z : {k : J // k ≠ j} := ⟨k,hk⟩
    change pull m j hm (sectionEquiv K j (ratio K j z.val)) = _
    rw [← chartEquiv_X K j z]
    refine (ConcreteCategory.congr_hom ha (chartEquiv K j (X z))).trans ?_
    change ev ((chartEquiv K j).symm (chartEquiv K j (X z))) = _
    rw [RingEquiv.symm_apply_apply, show ev (X z) = r k by
      unfold ev
      rw [eval₂Hom_X']]
  refine ⟨m, ?_, ?_, ?_⟩
  · have hcoeff : CommRingCat.ofHom ((chartEquiv K j).toRingHom.comp C) ≫ a = c := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      change ev ((chartEquiv K j).symm (chartEquiv K j (C b))) = c.hom b
      rw [RingEquiv.symm_apply_apply]
      exact eval₂Hom_C _ _ _
    unfold m
    rw [Category.assoc, Category.assoc, Category.assoc, chart_projection, ← Spec.map_comp, hcoeff]
    unfold c
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · intro k
    change m ⁻¹ᵁ Proj.basicOpen (grading J K) (X k) = _
    rw [pull_homogeneous_open m j hm (X k) (isHomogeneous_X K k)]
    change Y.basicOpen (homValue m j hm (X k)) = _
    rw [homValue_X, hc]
  · intro T t ht k
    have he := Scheme.Hom.appLE_comp_appLE t m (U K j) ⊤ ⊤ hm.ge
      (show ⊤ ≤ t ⁻¹ᵁ ⊤ by rw [Scheme.Hom.preimage_top])
    have htapp : t.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) = t.appTop := by
      exact Scheme.Hom.appLE_eq_app (f := t) (U := ⊤)
    rw [htapp] at he
    rw [← hc k]
    exact (ConcreteCategory.congr_hom he (sectionEquiv K j (ratio K j k))).symm
end Q484.Projection

namespace Q484.Projection
open ProjectiveChart Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

/-- Local frame representation for the prescribed family v. The open indexed by
none is the specified chart of e. The input still needs to be instantiated
with the original line bundle and its actual section family. -/
theorem n6_linear_system_from_frames {K I : Type} [Field K] {g : ℕ}
    (X : Over (Spec (.of K))) (e : X.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (D : Option (Fin g) → X.left.Opens) (noneOpen : D none = e ⁻¹ᵁ U K i)
    (covering : ∀ x : X.left, ∃ j, x ∈ D j)
    (r : ∀ j, Option (Fin g) → Γ((D j).toScheme, ⊤))
    (diag : ∀ j, r j j = 1)
    (locus : ∀ j k, (D j).toScheme.basicOpen (r j k) = (D j).ι ⁻¹ᵁ D k)
    (changeFrame : ∀ j k (T : Scheme.{0}) (t : T ⟶ (D j).toScheme)
      (u : T ⟶ (D k).toScheme), t ≫ (D j).ι = u ≫ (D k).ι →
      ∀ a, t.appTop (r j k) * u.appTop (r k a) = t.appTop (r j a)) :
    ∃ π : X.left ⟶ space (Option (Fin g)) K,
      π ≫ projection (Option (Fin g)) K = X.hom ∧
      (∀ j, π ⁻¹ᵁ U K j = D j) ∧ π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i ∧
      ∀ j (T : Scheme.{0}) (t : T ⟶ (D j).toScheme),
        ∃ hj : (t ≫ (D j).ι ≫ π) ⁻¹ᵁ U K j = ⊤,
          ∀ k, coord (t ≫ (D j).ι ≫ π) j hj k = t.appTop (r j k) := by
  classical
  choose m hm using fun j => n6_local_chart (D j).toScheme ((D j).ι ≫ X.hom) j (r j) (diag j)
  obtain ⟨π, hπ, ho, hn, _, hc⟩ := n6_glue_linear_system (g := g) X
    (fun j => {x | x ∉ D j}) none id rfl
    (fun x => by
      obtain ⟨j,hj⟩ := covering x
      exact ⟨j, fun h => h hj⟩)
    D (fun j x => not_not.symm) m (fun j => (hm j).1)
    (fun j k => ((hm j).2.1 k).trans (locus j k))
    (fun j _ t k => t.appTop (r j k)) (fun j => (hm j).2.2) changeFrame
  exact ⟨π, hπ, ho, hn.trans noneOpen, hc⟩
end Q484.Projection

namespace Q484.Projection
open ProjectiveChart Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

theorem n6_linear_system_chosen {K I S : Type} [Field K] {g : ℕ}
    (X : Over (Spec (.of K))) (e : X.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (zero : S → Set X.left) (h : S) (v : Option (Fin g) → S) (hv : v none = h)
    (cover : ∀ x : X.left, ∃ j, x ∉ zero (v j))
    (D : S → X.left.Opens) (locus : ∀ s x, x ∈ D s ↔ x ∉ zero s)
    (first : D h = e ⁻¹ᵁ U K i)
    (ratioSection : ∀ s : S, S → Γ((D s).toScheme, ⊤))
    (diag : ∀ s, ratioSection s s = 1)
    (basic : ∀ s t, (D s).toScheme.basicOpen (ratioSection s t) = (D s).ι ⁻¹ᵁ D t)
    (transition : ∀ s t (T : Scheme.{0}) (u : T ⟶ (D s).toScheme)
      (w : T ⟶ (D t).toScheme), u ≫ (D s).ι = w ≫ (D t).ι →
      ∀ b, u.appTop (ratioSection s t) * w.appTop (ratioSection t b) =
        u.appTop (ratioSection s b)) :
    ∃ π : X.left ⟶ space (Option (Fin g)) K,
      π ≫ projection (Option (Fin g)) K = X.hom ∧
      (∀ j, π ⁻¹ᵁ U K j = D (v j)) ∧ π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i ∧
      ∀ j (T : Scheme.{0}) (u : T ⟶ (D (v j)).toScheme),
        ∃ hj : (u ≫ (D (v j)).ι ≫ π) ⁻¹ᵁ U K j = ⊤,
          ∀ k, coord (u ≫ (D (v j)).ι ≫ π) j hj k = u.appTop (ratioSection (v j) (v k)) := by
  apply n6_linear_system_from_frames X e i (fun j => D (v j))
    (by rw [hv,first]) _ (fun j k => ratioSection (v j) (v k))
    (fun j => diag _) (fun j k => basic _ _) (fun j k T u w hu a =>
      transition _ _ T u w hu _)
  intro x
  obtain ⟨j,hj⟩ := cover x
  exact ⟨j,(locus _ _).mpr hj⟩

end Q484.Projection
