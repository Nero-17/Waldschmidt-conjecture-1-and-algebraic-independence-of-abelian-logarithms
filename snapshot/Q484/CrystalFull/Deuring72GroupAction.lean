import Q484.Crystal.TraceCanonicalAction
import Q484.Crystal.TraceCurveAddition
import Q484.Crystal.TraceGlobalWitness
import Q484.Crystal.TraceSchemeLocal
import Q484.Crystal.TraceSpecialOpen
import Q484.Crystal.TraceRingGen
import Q484.Crystal.TraceChartWitness
import Q484.Crystal.TraceLocalizationFormula
import Q484.Crystal.TraceReductionExt
import Q484.Crystal.InfPoints

open CategoryTheory.Limits CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
open Q484.Crystal
universe u

set_option maxHeartbeats 4200000 in
theorem deuring72_group_action {L k : Type u} [Field L] [DecidableEq L]
    [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (C : ValuationSubring L) (t : C →+* k) [IsLocalHom t]
    (F D : WeierstrassCurve L) [F.IsElliptic] [D.IsElliptic]
    (Y : WeierstrassCurve k) [Y.IsElliptic]
    (u : F.toAffine.Point →+ Y.toAffine.Point) (r : D.toAffine.Point →+ Y.toAffine.Point)
    (ru : TracePointResidue (B := ↥C) C.toSubring.subtype t F Y u)
    (rv : TracePointResidue (B := ↥C) C.toSubring.subtype t D Y r)
    (surj : Function.Surjective u) (β : AddMonoid.End Y.toAffine.Point) (hn : β ≠ 0)
    (Z N : WeierstrassCurve.Affine C)
    (gf : F = Z.map C.toSubring.subtype) (gd : D = N.map C.toSubring.subtype)
    (sf : Y = Z.map t) (sd : Y = N.map t)
    {X T : Scheme.{u}} (j : Spec (.of Z.CoordinateRing) ⟶ X)
    (l : Spec (.of N.CoordinateRing) ⟶ T) [IsOpenImmersion j] [IsOpenImmersion l]
    (m : X ⟶ T) (b : T ⟶ Spec (.of ↥C))
    (hj : j ≫ m ≫ b = Spec.map (CommRingCat.ofHom (algebraMap C Z.CoordinateRing)))
    (hl : l ≫ b = Spec.map (CommRingCat.ofHom (algebraMap C N.CoordinateRing)))
    (o : Spec (.of ↥C) ⟶ X) (o' : Spec (.of ↥C) ⟶ T)
    (ho : Disjoint (Set.range o) (Set.range j))
    (ho' : Disjoint (Set.range o') (Set.range l))
    [IsClosedImmersion o'] (cover : Set.range o' ∪ Set.range l = Set.univ)
    (sectionO : o' ≫ b = 𝟙 _) (zero : o ≫ m = o')
    (μ : pullback (m ≫ b) (m ≫ b) ⟶ X) (ν : pullback b b ⟶ T)
    (square : μ ≫ m = traceCurveSquare (m ≫ b) b m rfl ≫ ν)
    (source : ∀ P Q,
      (traceCanonicalChart C.toSubring.subtype Z j F gf o ho).point (P+Q) =
        traceCurveAddition (m ≫ b) μ
          ((traceCanonicalChart C.toSubring.subtype Z j F gf o ho).point P)
          ((traceCanonicalChart C.toSubring.subtype Z j F gf o ho).point Q))
    (target : ∀ P Q,
      (traceCanonicalChart C.toSubring.subtype N l D gd o' ho').point (P+Q) =
        traceCurveAddition b ν
          ((traceCanonicalChart C.toSubring.subtype N l D gd o' ho').point P)
          ((traceCanonicalChart C.toSubring.subtype N l D gd o' ho').point Q))
    (spec : ∀ P, (traceCanonicalChart t Z j Y sf o ho).point P ≫ m =
      (traceCanonicalChart t N l Y sd o' ho').point (β P)) :
    ∃ q : F.toAffine.Point →+ D.toAffine.Point, TraceRationalMap q ∧
      ∀ x, r (q x) = β (u x) := by
  obtain ⟨q,gen,_⟩ := trace_canonical_action C.toSubring.subtype Z N j l F D
    gf gd o o' ho ho' cover m b sectionO zero hj hl
    (traceCurveAddition (m ≫ b) μ) (traceCurveAddition b ν) source target
    (trace_curve_addition_hom b m μ ν square (Spec.map (CommRingCat.ofHom C.toSubring.subtype)))
  obtain ⟨P,hp⟩ : ∃ P, β P ≠ 0 := by
    by_contra! h
    exact hn (AddMonoidHom.ext h)
  have hp0 : P ≠ 0 := fun h => hp (by rw [h,map_zero])
  obtain ⟨v,hv,hP⟩ := trace_ring_point_surj t Z Y sf P hp0
  obtain ⟨w,hw,hQ⟩ := trace_ring_point_surj t N Y sd (β P) hp
  let cs := traceCanonicalChart t Z j Y sf o ho
  let ds := traceCanonicalChart t N l Y sd o' ho'
  have comm : Spec.map (CommRingCat.ofHom v) ≫ j ≫ m = Spec.map (CommRingCat.ofHom w) ≫ l := by
    rw [← Category.assoc, ← cs.affine v hv, ← ds.affine w hw, hP, hQ]
    exact spec P
  obtain ⟨d,hd,π,sq,hπ⟩ := traceSchemeLocal j l m _ _ comm b hj hl
  obtain ⟨pt,hpt⟩ := trace_away_point ↥C Z.CoordinateRing k t v hv d hd
  have ag := trace_scheme_points_of_global C.toSubring.subtype Z N j l F D gf gd
    (traceCanonicalChart _ Z j F gf o ho) (traceCanonicalChart _ N l D gd o' ho')
    m q gen π hπ sq.symm
  have aspec := trace_scheme_points_of_global t Z N j l Y Y sf sd cs ds m β spec π hπ sq.symm
  have cg := trace_action_of_morphism _ _ _ _ _ _ _ _ _
    (trace_morphism_points_of_scheme _ _ _ π hπ _ _ _ _ _ ag)
  have cr := trace_action_of_morphism _ _ _ _ _ _ _ _ _
    (trace_morphism_points_of_scheme _ _ _ π hπ _ _ _ _ _ aspec)
  obtain ⟨H,hH⟩ := trace_ring_gen Z d
  obtain ⟨y,hy,hyH⟩ := trace_chart_witness t Z d (Localization.Away d) Y sf H hH pt hpt
  obtain ⟨x,hx,hxH⟩ := trace_open_lift (B := ↥C) C.toSubring.subtype t F Y u ru surj H y hy hyH
  let S := algebraMap Z.CoordinateRing (Localization.Away d) ∘ traceRingCoords Z
  let R := (traceSchemePull π hπ) ∘ traceRingCoords N
  have og := trace_open_of_morphism (B := ↥C) C.toSubring.subtype Z d (Localization.Away d)
    S R rfl rfl F D gf q H hH x hx hxH cg
  have os := trace_open_of_morphism t Z d (Localization.Away d)
    S R rfl rfl Y Y sf β H hH y hy hyH cr
  obtain ⟨P',Q',hg,hs⟩ := trace_common_of_localization (B := ↥C) C.toSubring.subtype t
    Z (Localization.Away d) d S R rfl rfl F D Y q β og os
  haveI : Infinite Y.toAffine.Point := infinite_affine_points Y.toAffine
  exact ⟨q, trace_common_rational C.toSubring.subtype F D q P' Q' hg,
    trace_reduction_ext u surj (r.comp q) (β.comp u)
      (trace_common_reduction (B := ↥C) C.toSubring.subtype t F D Y q β P' Q' hg hs u r ru rv)⟩

#print axioms deuring72_group_action
end Q484.CrystalFull
