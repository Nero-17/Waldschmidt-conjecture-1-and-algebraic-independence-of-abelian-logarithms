import Q484.JointCrystal.Entry75SchemeCast
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Geometry Q484.Mixed WeierstrassCurve.Affine
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem entry75OpenChartAt {L F : Type} [Field L] [Field F] [DecidableEq F] [Algebra L F]
    (W : WeierstrassCurve.Affine L) [(W.baseChange F).IsElliptic]
    (X : Over (Spec (.of L))) [GrpObj X] [IsCommMonObj X]
    (b : fieldRows X F ≃+ (W.baseChange F).Point)
    (j : Spec (.of W.CoordinateRing) ⟶ X.left) [IsOpenImmersion j]
    (o : Spec (.of L) ⟶ X.left)
    (outside : Disjoint (Set.range o) (Set.range j))
    (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap L W.CoordinateRing)))
    (ho : o = (0 : fieldRows X L).toMul.left)
    (coord : ∀ (y : fieldRows X F) (v : W.CoordinateRing →+* F),
      y.toMul.left = Spec.map (CommRingCat.ofHom v) ≫ j →
      affineCoords (W.baseChange F) (b y) = v ∘ traceRingCoords W) :
    ∀ P, (traceCanonicalChart (algebraMap L F) W j (W.baseChange F) rfl o outside).point P =
      (b.symm P).toMul.left := by
  have zero : Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ o =
      (0 : fieldRows X F).toMul.left := by
    rw [ho]
    exact congrArg (fun y : fieldRows X F => y.toMul.left) (map_zero (towerPoints L L F X))
  intro P
  by_cases hp : P = 0
  · rw [hp,trace_canonical_zero,map_zero,zero]
  obtain ⟨v,hv,rfl⟩ := trace_ring_point_surj (algebraMap L F) W (W.baseChange F) rfl P hp
  have over : (Spec.map (CommRingCat.ofHom v) ≫ j) ≫ X.hom = (Over.mk (fieldSpecMap L F)).hom := by
    rw [Category.assoc,hj,← Spec.map_comp]
    have ev : CommRingCat.ofHom (algebraMap L W.CoordinateRing) ≫ CommRingCat.ofHom v =
        CommRingCat.ofHom (algebraMap L F) := by
      ext z
      exact hv z
    rw [ev]
    rfl
  let y : fieldRows X F := Additive.ofMul (Over.homMk (Spec.map (CommRingCat.ofHom v) ≫ j) over)
  have bynz : b y ≠ 0 := by
    intro h
    have hy : y = 0 := b.injective (h.trans (map_zero b).symm)
    have he : Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ o =
        Spec.map (CommRingCat.ofHom v) ≫ j := zero.trans (congrArg (fun t : fieldRows X F => t.toMul.left) hy.symm)
    let p : PrimeSpectrum F := ⊥
    have he' := congrArg (fun f : Spec (.of F) ⟶ X.left => f p) he
    exact Set.disjoint_left.mp outside ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) p,rfl⟩
      ⟨Spec.map (CommRingCat.ofHom v) p,he'.symm⟩
  have eq : b y = traceRingPoint (algebraMap L F) W (W.baseChange F) rfl v hv :=
    affineCoords_inj (W.baseChange F) bynz hp ((coord y v rfl).trans
      (trace_ring_point_coords (algebraMap L F) W (W.baseChange F) rfl v hv))
  rw [TraceFiberChart.affine,← eq,b.symm_apply_apply]
  try rfl

#print axioms entry75OpenChartAt
end Q484.JointCrystal
