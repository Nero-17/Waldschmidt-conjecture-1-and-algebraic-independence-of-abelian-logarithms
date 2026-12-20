import Q484.JointCrystal.Entry75SchemeGraph
import Q484.JointCrystal.Entry75SchemeCommL
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Readout Q484.Geometry Q484.Mixed
set_option maxHeartbeats 3200000
private theorem rationalChart {L : Type} [Field L] (i : L →+* ℂ)
    (W : WeierstrassCurve.Affine L) (E : WeierstrassCurve ℂ) [E.IsElliptic]
    (he : E = W.map i) (a : AddMonoid.End E.toAffine.Point) (nz : a ≠ 0)
    {X : Scheme} (j : Spec (.of W.CoordinateRing) ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of L)) (o : Spec (.of L) ⟶ X)
    (outside : Disjoint (Set.range o) (Set.range j))
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap L W.CoordinateRing)))
    (m : X ⟶ X) (hm : m ≫ p = p)
    (gen : ∀ P, (traceCanonicalChart i W j E he o outside).point P ≫ m =
      (traceCanonicalChart i W j E he o outside).point (a P)) :
    ∃ T, represents E T a := by
  let cg := traceCanonicalChart i W j E he o outside
  have hn : ∃ P, a P ≠ 0 := by
    by_contra! h
    exact nz (AddMonoidHom.ext h)
  obtain ⟨P,hP⟩ := hn
  have hp : P ≠ 0 := fun h => hP (h ▸ map_zero a)
  obtain ⟨v,hv,hv'⟩ := trace_ring_point_surj i W E he P hp
  obtain ⟨w,hw,hw'⟩ := trace_ring_point_surj i W E he (a P) hP
  have comm : Spec.map (CommRingCat.ofHom v) ≫ j ≫ m = Spec.map (CommRingCat.ofHom w) ≫ j := by
    rw [← Category.assoc,← cg.affine v hv,← cg.affine w hw,hv',hw',gen]
  obtain ⟨d,hd',π,square,hπ⟩ := traceSchemeLocal j j m _ _ comm p (by rw [hm,hj]) hj
  obtain ⟨point,hpoint⟩ := trace_away_point L W.CoordinateRing ℂ i v hv d hd'
  obtain ⟨H,heq⟩ := trace_ring_gen W d
  obtain ⟨t,ht,htd⟩ := trace_chart_witness i W d (Localization.Away d) E he H heq point hpoint
  have g := trace_scheme_points_of_global _ W W j j E E he he cg cg m a gen π hπ square.symm
  have g' := trace_morphism_points_of_scheme _ W W π hπ E E he he a g
  let S := algebraMap W.CoordinateRing (Localization.Away d) ∘ traceRingCoords W
  let Y := traceSchemePull π hπ ∘ traceRingCoords W
  have h := trace_open_of_morphism i W d (Localization.Away d) S Y rfl rfl E E he a H heq
    t ht htd (trace_action_of_morphism _ _ _ _ _ _ _ _ _ g')
  obtain ⟨U,V,rep,_⟩ := trace_common_of_localization i i W (Localization.Away d)
    d S Y rfl rfl E E E a a h h
  exact ⟨_,represents_of_common i E a U V rep⟩

theorem entry75SchemeRational {L : Type} [Field L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine L) [(W.baseChange ℂ).toAffine.IsElliptic]
    (X : Over (Spec (.of L))) [GrpObj X] [IsCommMonObj X]
    (bC : fieldRows X ℂ ≃+ (W.baseChange ℂ).Point) (g : X ⟶ X) [IsMonHom g]
    (j : Spec (.of W.CoordinateRing) ⟶ X.left) [IsOpenImmersion j]
    (o : Spec (.of L) ⟶ X.left)
    (outside : Disjoint (Set.range o) (Set.range j))
    (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap L W.CoordinateRing)))
    (chart : ∀ P, (traceCanonicalChart (algebraMap L ℂ) W j (W.baseChange ℂ) rfl o outside).point P =
      (bC.symm P).toMul.left)
    (nz : bC.toAddMonoidHom.comp ((mapFieldPoints (L:=ℂ) g).comp bC.symm.toAddMonoidHom) ≠ 0) :
    ∃ T, represents (W.baseChange ℂ) T
      (bC.toAddMonoidHom.comp ((mapFieldPoints (L:=ℂ) g).comp bC.symm.toAddMonoidHom)) := by
  letI : (W.baseChange ℂ).IsElliptic := inferInstanceAs (W.baseChange ℂ).toAffine.IsElliptic
  apply rationalChart (algebraMap L ℂ) W (W.baseChange ℂ) rfl _ nz j X.hom o outside hj g.left (Over.w g)
  intro P
  rw [chart,chart]
  change _ = (bC.symm (bC (mapFieldPoints g (bC.symm P)))).toMul.left
  rw [bC.symm_apply_apply]
  rfl
#print axioms entry75SchemeRational
end Q484.JointCrystal

