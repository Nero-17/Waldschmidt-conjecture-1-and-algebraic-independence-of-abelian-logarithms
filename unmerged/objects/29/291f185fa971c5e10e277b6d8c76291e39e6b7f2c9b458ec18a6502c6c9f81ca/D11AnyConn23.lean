import Q484.Spread.GroupExtensionPoints
import Q484.Rank.D11Subscheme
import Q484.Rank.BaseDense

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
variable (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem d11AnyGeometricConn23 (A : AbelianVariety ℚ)
    (X : Over (Spec (.of ℚ))) [LocallyOfFiniteType X.hom]
    (i : X ⟶ A.variety)
    (j : pullback X.hom (fieldSpecMap ℚ Ω) ⟶
      pullback A.variety.hom (fieldSpecMap ℚ Ω))
    [IsClosedImmersion j]
    (hf : j ≫ pullback.fst A.variety.hom (fieldSpecMap ℚ Ω) =
      pullback.fst X.hom (fieldSpecMap ℚ Ω) ≫ i.left)
    (hs : j ≫ pullback.snd A.variety.hom (fieldSpecMap ℚ Ω) =
      pullback.snd X.hom (fieldSpecMap ℚ Ω))
    (H : AddSubgroup (A.pointsOver Ω))
    (hc : letI := baseTopology A Ω; IsConnected (H : Set (A.pointsOver Ω)))
    (hr : ∀ x : A.pointsOver Ω, x ∈ H ↔
      ∃ y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X, y ≫ i = x.toMul) :
    ConnectedSpace ↥(pullback X.hom (fieldSpecMap ℚ Ω) : Scheme) := by
  letI := baseTopology A Ω
  let B := Over.mk (pullback.snd X.hom (fieldSpecMap ℚ Ω))
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.snd X.hom (fieldSpecMap ℚ Ω))
    infer_instance
  let S := baseSupport A Ω '' (H : Set (A.pointsOver Ω))
  have ht : Topology.IsInducing (baseSupport A Ω) := ⟨rfl⟩
  have hS : _root_.IsConnected S := hc.image _ ht.continuous.continuousOn
  have sub : S ⊆ Set.range j := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := (hr x).mp hx
    let u : Spec (.of Ω) ⟶ pullback X.hom (fieldSpecMap ℚ Ω) :=
      pullback.lift y.left (𝟙 _) (by rw [Over.w, Category.id_comp]; rfl)
    have he : u ≫ j = baseLift A Ω x := by
      apply pullback.hom_ext
      · rw [Category.assoc,hf,← Category.assoc,baseLift_fst]
        simp only [u,pullback.lift_fst]
        exact congrArg (fun k : Over.mk (fieldSpecMap ℚ Ω) ⟶ A.variety => k.left) hy
      · rw [Category.assoc,hs,baseLift_snd]
        exact pullback.lift_snd _ _ _
    exact ⟨u (⊥ : PrimeSpectrum Ω), congrArg (fun k => k (⊥ : PrimeSpectrum Ω)) he⟩
  have hd : Dense (j ⁻¹' S) := by
    apply (dense_closedPoints_over_field B).mono
    intro z hz
    obtain ⟨q,hq⟩ := exists_point_of_closed B z hz
    have hw : q.left ≫ pullback.snd X.hom (fieldSpecMap ℚ Ω) = 𝟙 _ := Over.w q
    have hqf : (q.left ≫ pullback.fst X.hom (fieldSpecMap ℚ Ω)) ≫
        X.hom = fieldSpecMap ℚ Ω := by
      rw [Category.assoc,pullback.condition,← Category.assoc,hw,Category.id_comp]
    let y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X :=
      Over.homMk (q.left ≫ pullback.fst X.hom (fieldSpecMap ℚ Ω)) hqf
    let x : A.pointsOver Ω := Additive.ofMul (y ≫ i)
    have he : baseLift A Ω x = q.left ≫ j := by
      apply pullback.hom_ext
      · rw [baseLift_fst,Category.assoc,hf,← Category.assoc]
        rfl
      · rw [baseLift_snd,Category.assoc,hs]; exact hw.symm
    refine ⟨x,(hr x).mpr ⟨y,rfl⟩,?_⟩
    unfold baseSupport
    rw [he,← hq]
    rfl
  have hp : _root_.IsPreconnected (j ⁻¹' S) := by
    apply (Scheme.Hom.isClosedEmbedding j).isInducing.isPreconnected_image.mp
    rw [Set.image_preimage_eq_of_subset sub]
    exact hS.isPreconnected
  obtain ⟨a,ha⟩ := hS.nonempty
  obtain ⟨b,hb⟩ := sub ha
  have hk : _root_.IsConnected (j ⁻¹' S) := ⟨⟨b,show j b ∈ S from hb.symm ▸ ha⟩,hp⟩
  rw [connectedSpace_iff_univ,← hd.closure_eq]
  exact hk.closure

#print axioms d11AnyGeometricConn23

theorem d11AnyBaseConn23 (A : AbelianVariety ℚ)
    (X : Over (Spec (.of ℚ))) (i : X ⟶ A.variety) [IsClosedImmersion i.left]
    (H : AddSubgroup (A.pointsOver Ω))
    (hc : letI := baseTopology A Ω; IsConnected (H : Set (A.pointsOver Ω)))
    (hr : ∀ x : A.pointsOver Ω, x ∈ H ↔
      ∃ y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X, y ≫ i = x.toMul) :
    ConnectedSpace ↥(pullback X.hom (fieldSpecMap ℚ Ω) : Scheme) := by
  letI : LocallyOfFiniteType X.hom := by
    rw [← Over.w i]
    infer_instance
  have sq := Q484.Spread.baseChangeSquare (fieldSpecMap ℚ Ω) i
  letI : IsClosedImmersion ((Over.pullback (fieldSpecMap ℚ Ω)).map i).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
  exact d11AnyGeometricConn23 Ω A X i ((Over.pullback (fieldSpecMap ℚ Ω)).map i).left
    sq.w (Over.w ((Over.pullback (fieldSpecMap ℚ Ω)).map i)) H hc hr

#print axioms d11AnyBaseConn23
end Q484.Rank

