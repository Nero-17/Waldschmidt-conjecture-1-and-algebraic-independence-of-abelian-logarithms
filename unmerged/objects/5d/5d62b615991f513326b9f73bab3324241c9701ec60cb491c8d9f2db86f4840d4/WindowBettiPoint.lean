import Q484.JointCrystal.ActualColumnPool
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {K M L : Type} [Field K] [Field M] [Field L] [Algebra K M] [Algebra K L]
  [Algebra M L] [IsScalarTower K M L] [Normal K M] [IsGalois M L] [Normal K L]
  [DecidableEq M] [DecidableEq L] (W : WeierstrassCurve.Affine K)
  (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
  (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
  (hb : letI := weierstrassAction W L
        ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y)
local notation "P" => schemePoints B (Over.mk (fieldSpecMap K M))
include hb in
theorem windowBettiPoint :
    ∃ φ : P →+ Point (W.baseChange M), Function.Injective φ ∧
      (∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K M L) (φ y) =
        b (towerPoints K M L B y)) ∧
      ∀ (g : M ≃ₐ[K] M) y, φ (g • y) = Point.map (W' := W) g.toAlgHom (φ y) := by
  let j := Point.map (W' := W) (IsScalarTower.toAlgHom K M L)
  have hj : Function.Injective j := Point.map_injective _
  let h := b.toAddMonoidHom.comp (towerPoints K M L B)
  have comm (g : L ≃ₐ[K] L) (y : P) :
      h ((g.restrictNormal M) • y) = Point.map (W' := W) g.toAlgHom (h y) :=
    (congrArg b (towerPoints_commutes K M L B g y)).trans (hb g _)
  have desc (y : P) : ∃ z, j z = h y := by
    have fix (g : L ≃ₐ[M] L) : Point.map (W' := W) (g.restrictScalars K).toAlgHom (h y) = h y := by
      have eq : (g.restrictScalars K).restrictNormal M = 1 := by
        ext x
        apply (algebraMap M L).injective
        rw [AlgEquiv.restrictNormal_commutes]
        exact g.commutes x
      rw [← comm, eq, one_smul]
    cases hy : h y with
    | zero => exact ⟨0,map_zero j⟩
    | some x z hn =>
      have xy (g : L ≃ₐ[M] L) : g x = x ∧ g z = z := by
        have a := fix g
        rw [hy,Point.map_some] at a
        exact Point.some.inj a
      obtain ⟨u,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr (fun g => (xy g).1)
      obtain ⟨v,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr (fun g => (xy g).2)
      have hu : (W.baseChange M).Nonsingular u v := by
        apply ((W.baseChange M).map_nonsingular (algebraMap M L).injective u v).mp
        change (WeierstrassCurve.map (WeierstrassCurve.map W (algebraMap K M)) (algebraMap M L)).toAffine.Nonsingular _ _
        rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq K M L]
        exact hn
      exact ⟨Point.some u v hu,rfl⟩
  choose f hf using desc
  let φ : P →+ Point (W.baseChange M) := {
    toFun := f
    map_zero' := hj (by rw [hf,map_zero,map_zero])
    map_add' := fun a c => hj (by rw [hf,map_add,map_add,hf,hf]) }
  refine ⟨φ, fun x y he => towerPoints_injective K M L B (b.injective
    ((hf x).symm.trans ((congrArg j he).trans (hf y)))), hf, ?_⟩
  intro g y
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L g
  apply hj
  change j (f (σ.restrictNormal M • y)) = j (Point.map (W' := W) (σ.restrictNormal M).toAlgHom (f y))
  rw [hf,comm,← hf]
  generalize f y = z
  cases z with
  | zero => rfl
  | some x z hn =>
    unfold j
    simp only [Point.map_some]
    congr 1 <;> exact (σ.restrictNormal_commutes M _).symm

#print axioms windowBettiPoint
end
end Q484.JointCrystal



