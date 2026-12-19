import Q484.Katz.PointEnd
import Q484.Height.WeierstrassAction
import Q484.Katz.Entry77ModelFieldExtra

namespace Q484.Katz
open Q484.Height Q484.Crystal WeierstrassCurve.Affine MvPolynomial Filter
attribute [local instance] weierstrassAction
variable {L : Type} [Field L] [CharZero L] [DecidableEq L]

noncomputable def entry77ChartCoeffs (P Q : Bool → MvPolynomial Bool L) : Finset L :=
  Finset.univ.biUnion fun i => ((P i).support.image (P i).coeff ∪ (Q i).support.image (Q i).coeff)

theorem entry77_chart_defined [IsAlgClosed L] (F : IntermediateField ℚ L)
    (W : WeierstrassCurve.Affine F) [(W.baseChange L).IsElliptic]
    (P Q : Bool → MvPolynomial Bool L) (mem : ∀ z ∈ entry77ChartCoeffs P Q, z ∈ F)
    (f : AddMonoid.End (Point (W.baseChange L))) (D : Set (Point (W.baseChange L)))
    (hd : Dᶜ.Finite) (chart : ∀ x ∈ D, onGraph (W.baseChange L) P Q x (f x))
    (g : L ≃ₐ[F] L) (x : Point (W.baseChange L)) :
    f (g • x) = g • f x := by
  letI : Infinite (Point (W.baseChange L)) := infinite_affine_points _
  have fix (R : MvPolynomial Bool L) (h : ∀ z ∈ R.support.image R.coeff, z ∈ F) :
      MvPolynomial.map g.toRingEquiv.toRingHom R = R := by
    ext i
    rw [coeff_map]
    by_cases hi : i ∈ R.support
    · exact g.commutes (⟨R.coeff i,h _ (Finset.mem_image_of_mem _ hi)⟩ : F)
    · rw [notMem_support_iff.mp hi,map_zero]
  have evalfix (R : MvPolynomial Bool L) (h : ∀ z ∈ R.support.image R.coeff, z ∈ F)
      (y : Point (W.baseChange L)) :
      g (eval (affineCoords _ y) R) = eval (affineCoords _ (g • y)) R := by
    have hc : g.toRingEquiv.toRingHom ∘ affineCoords _ y = affineCoords _ (g • y) := by
      funext i
      cases y with
      | zero => exact map_zero g
      | some a b _ => cases i <;> rfl
    conv_rhs => rw [← fix R h, MvPolynomial.eval_map, ← hc]
    change g.toRingEquiv.toRingHom (eval₂ (RingHom.id L) _ R) = _
    rw [eval₂_comp_left,RingHom.comp_id]
  have agree (y : Point (W.baseChange L)) (hy : y ∈ D) (hg : g • y ∈ D) :
      f (g • y) = g • f y := by
    have a := chart y hy
    have b := chart _ hg
    have hn : g • f y ∈ affineOpen (W.baseChange L) := by
      intro e
      exact a.2.2.1 ((MulAction.injective g) (e.trans (smul_zero g).symm))
    apply affineCoords_inj _ b.2.2.1 hn
    funext i
    have hc : affineCoords _ (g • f y) i = g (affineCoords _ (f y) i) := by
      generalize f y = z
      cases z with
      | zero => exact (map_zero g).symm
      | some u v _ => cases i <;> rfl
    rw [b.2.2.2 i,hc,a.2.2.2 i,map_div₀,
      evalfix (P i) (fun z hz => mem z (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union_left _ hz⟩)),
      evalfix (Q i) (fun z hz => mem z (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union_right _ hz⟩))]
  have h : ∀ᶠ y in cofinite, y ∈ D := hd
  have e : ∀ᶠ y in cofinite, f (g • y) = g • f y := by
    filter_upwards [h,(MulAction.injective g).tendsto_cofinite.eventually h] with y hy hg
    exact agree y hy hg
  obtain ⟨y,hy,hxy⟩ := (e.and ((add_right_injective x).tendsto_cofinite.eventually e)).exists
  change f (g • (x+y)) = g • f (x+y) at hxy
  rw [smul_add,map_add,map_add,smul_add,hy] at hxy
  exact add_right_cancel hxy

#print axioms entry77_chart_defined
end Q484.Katz
