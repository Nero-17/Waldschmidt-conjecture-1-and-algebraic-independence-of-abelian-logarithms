import Q484.AddGraph.Standard
import Q484.Main.ProjectiveCoordinates
import Q484.Geometry.SectionExtension
import Q484.Local.AnalyticPull

open CategoryTheory AlgebraicGeometry Filter Topology
open Q484.Geometry Q484.Main Q484.Local Q484.AddGraph Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical

namespace Q484.PackSeven
noncomputable section
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {K I L : Type} [Field K] [NontriviallyNormedField L]

def n7ChartValue (j k : I) (y : Spec (.of L) ⟶ space I K) : L :=
  if h : inChart y j then affineCoord y j h k else 0

theorem n7ChartValue_eq (j k : I) (y : Spec (.of L) ⟶ space I K) (h : inChart y j) :
    n7ChartValue j k y = affineCoord y j h k := dif_pos h

private theorem n7ChartAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace L E]
    {R : Type} [CommRing R] (G : Spec (.of R) ⟶ space I K)
    (ev : E → R →+* L) (ha : ∀ a, AnalyticAt L (fun x => ev x a) 0)
    (y : E → (Spec (.of L) ⟶ space I K))
    (rep : ∀ x, y x = Spec.map (CommRingCat.ofHom (ev x)) ≫ G)
    (j : I) (h : inChart (y 0) j) (k : I) :
    AnalyticAt L (fun x => n7ChartValue j k (y x)) 0 := by
  rw [rep] at h
  refine analyticPull G (U K j) (sectionEquiv K j (ratio K j k)) ev ha h _ ?_
  intro x hx
  rw [rep x]
  exact n7ChartValue_eq j k _ hx

private theorem n7ChartNear {E : Type} [NormedAddCommGroup E] [Fintype I]
    [IsUltrametricDist L] (Y : I → E → L)
    (cont : ∀ k, ContinuousAt (Y k) 0) (bound : ∀ k, ‖Y k 0‖ ≤ 1) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ k, ‖Y k x‖ ≤ 1 := by
  apply eventually_all.mpr
  intro k
  have near : ∀ᶠ x in 𝓝 (0 : E), Y k x ∈ Metric.ball (Y k 0) 1 :=
    (cont k).eventually (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [near] with x hx
  rw [Metric.mem_ball,dist_eq_norm] at hx
  have ht := (IsUltrametricDist.norm_add_le_max (Y k x - Y k 0) (Y k 0)).trans
    (max_le hx.le (bound k))
  rwa [sub_add_cancel] at ht

theorem n7AnalyticTranslationChart [Fintype I] [Algebra K L] [IsUltrametricDist L]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (i j r : I) {E : Type} [NormedAddCommGroup E] [NormedSpace L E]
    (S : E → A.pointsOver L) (hS : S 0 = 0)
    (hz : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left
      (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K j)
    (hmax : ∀ h : inChart ((0 : A.pointsOver L).toMul.left ≫ e) j,
      ∀ k, ‖affineCoord ((0 : A.pointsOver L).toMul.left ≫ e) j h k‖ ≤ 1)
    {R : Type} [CommRing R] (F : Spec (.of R) ⟶ A.variety.left)
    (ev : E → R →+* L)
    (rep : ∀ x, (S x).toMul.left = Spec.map (CommRingCat.ofHom (ev x)) ≫ F)
    (ha : ∀ a, AnalyticAt L (fun x => ev x a) 0)
    (near : ∀ᶠ x in 𝓝 (0 : E), inChart ((S x).toMul.left ≫ e) j) :
    let z : Over.mk (fieldSpecMap K K) ⟶ A.variety := 1
    let y₀ := fun k => ambientEval _ z hz (ratios A e ![i,j,r] 1 k)
    let y := fun x => (S x).toMul.left ≫ e
    let Y := fun k x => n7ChartValue j k (y x)
    (∀ k, Y k 0 = algebraMap K L (y₀ k)) ∧
    (∀ k, AnalyticAt L (Y k) 0) ∧ (∀ k, ContinuousAt (Y k) 0) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.closedBall (0 : E) δ,
      ∃ h : inChart (y x) j, (∀ k, Y k x = affineCoord (y x) j h k) ∧
        Y j x = 1 ∧ (∀ k, ‖Y k x‖ ≤ 1) ∧ Normalized (y x) (fun k => Y k x) := by
  intro z y₀ y Y
  have h0 : inChart (y 0) j := near.self_of_nhds
  have he : y 0 = fieldSpecMap K L ≫ (z.left ≫ e) := by
    unfold y
    rw [hS,← Category.assoc]
    have self : fieldSpecMap K K = 𝟙 (Spec (.of K)) := by
      change Spec.map (𝟙 (CommRingCat.of K)) = _
      exact Spec.map_id _
    let f : Over.mk (fieldSpecMap K L) ⟶ Over.mk (fieldSpecMap K K) :=
      Over.homMk (fieldSpecMap K L) (by
        change fieldSpecMap K L ≫ fieldSpecMap K K = fieldSpecMap K L
        rw [self,Category.comp_id])
    have unit : f ≫ z = (0 : A.pointsOver L).toMul :=
      MonObj.comp_one (M := A.variety) f
    exact congrArg (fun g : Over.mk (fieldSpecMap K L) ⟶ A.variety => g.left ≫ e) unit.symm
  have origin (k : I) : Y k 0 = algebraMap K L (y₀ k) := by
    have hL : inChart (fieldSpecMap K L ≫ (z.left ≫ e)) j := he ▸ h0
    have hK : y₀ k = sectionValue (U K j) (sectionEquiv K j (ratio K j k)) (z.left ≫ e) hz :=
      Q484.AddGraph.chartEval e j z hz k
    unfold Y
    rw [he,n7ChartValue_eq j k _ hL,hK]
    exact sectionValue_fieldSpecMap (K := K) (L := L) (U K j)
      (sectionEquiv K j (ratio K j k)) (z.left ≫ e) hL hz
  have repr (x : E) : y x = Spec.map (CommRingCat.ofHom (ev x)) ≫ (F ≫ e) := by
    unfold y
    rw [rep,Category.assoc]
  have analytic : ∀ k, AnalyticAt L (Y k) 0 :=
    n7ChartAnalytic (F ≫ e) ev ha y repr j h0
  have cont : ∀ k, ContinuousAt (Y k) 0 := fun k => (analytic k).continuousAt
  have bound (k : I) : ‖Y k 0‖ ≤ 1 := by
    unfold Y y
    rw [hS]
    have hm : inChart ((0 : A.pointsOver L).toMul.left ≫ e) j := by
      unfold y at h0
      rwa [hS] at h0
    rw [n7ChartValue_eq j k _ hm]
    exact hmax hm k
  have hall : ∀ᶠ x in 𝓝 (0 : E), inChart (y x) j ∧ ∀ k, ‖Y k x‖ ≤ 1 :=
    near.and (n7ChartNear Y cont bound)
  have hset : {x : E | inChart (y x) j ∧ ∀ k, ‖Y k x‖ ≤ 1} ∈ 𝓝 (0 : E) := hall
  obtain ⟨δ,hδ,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hset
  refine ⟨origin,analytic,cont,δ,hδ,?_⟩
  intro x hx
  have hx' : inChart (y x) j ∧ ∀ k, ‖Y k x‖ ≤ 1 := sub hx
  obtain ⟨h,hb⟩ := hx'
  have eq (k : I) : Y k x = affineCoord (y x) j h k := n7ChartValue_eq j k _ h
  refine ⟨h,eq,(eq j).trans (affineCoord_self _ _ h),hb,?_⟩
  rw [show (fun k => Y k x) = affineCoord (y x) j h from funext eq]
  exact ⟨fun k => by rw [← eq k]; exact hb k,⟨j,affineCoord_self _ _ h⟩,
    affineCoord_ne _ _ h,fun k hk t => affineCoord_mul _ _ _ h hk t⟩

#print axioms n7AnalyticTranslationChart
end
end Q484.PackSeven
