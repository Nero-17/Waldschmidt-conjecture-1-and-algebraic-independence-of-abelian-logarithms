import Q484.HeightFull.ChosenTowerKernel
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)
    {N : ℕ} [NeZero N] (σ : F →ₐ[L] ℂ)

variable (k : Fin E.degree)
def chosenTowerCoord (v : killedBy N (E.ambientPoints F)) : Fin 3 → F :=
  let y := E.project _ v.val
  if h : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 then
    ![vectorAt E v.val (sectionValueAt E e s 2 y h) k / algebraMap L F c,
      pivotRatios e 2 y h 0, 2 * pivotRatios e 2 y h 1]
  else 0

theorem chosenTowerCoord_spec (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (v : killedBy N (E.ambientPoints F)) (z t : ℂ) (hv : v ≠ 0)
    (he : data.expV (z,t) = chosenTowerIncl E σ N v) :
    data.S z ≠ 0 ∧ ∀ r : Fin 3, σ (chosenTowerCoord E e s c k v r) =
      ![t-data.ζ z,data.X z,data.Y z] r := by
  have hne := chosenTowerNonzero E e s c g₂ data σ v hv z t he
  have hproj : E.project _ (changePoint E σ v.val) = data.projC z :=
    (congrArg (E.project (Over.mk (fieldSpecMap L ℂ))) he.symm).trans (markedArchExpProject E e s hs c g₂ data z t)
  obtain ⟨hchart,hpivot⟩ := data.chart z hne
  let y := E.project _ v.val
  have eq : Additive.ofMul (changeArrow σ ≫ y.toMul) = data.projC z := by
    refine Eq.trans ?_ hproj
    exact congrArg Additive.ofMul (Category.assoc (changeArrow σ) v.val.toMul E.projection).symm
  have hch : (changeArrow σ ≫ y.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2 := by
    change (Additive.ofMul (changeArrow σ ≫ y.toMul) : A.pointsOver ℂ).toMul.left _ ∈ _
    rw [eq]
    exact hchart
  have hy := (change_mem σ _ y.toMul).mp hch
  have hcoord (j : Fin 3) : σ (pivotRatios e 2 y hy j) = ![data.X z,data.Y z / 2,1] j := by
    unfold pivotRatios
    rw [change_eval σ _ y.toMul _ hch]
    have aux : ∀ (w : A.pointsOver ℂ) (hw : w = data.projC z)
        (h : w.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2),
        pivotRatios e 2 w h j = ![data.X z,data.Y z / 2,1] j := by
      intro w hw; subst w; intro h; exact congrFun hpivot j
    exact aux _ eq hch
  have hn : (fun _ : Fin E.degree => c) ≠ 0 := fun h => hc (congrFun h k)
  have hB := vectorOrbitPoint E deg e s hs (fun _ => c) hn k σ v.val _ _ hproj hne hy rfl
  have hch' := data.ch z (t-data.ζ z) hne
  rw [sub_add_cancel,he] at hch'
  have hb := (vectorPairScale E (algebraMap L ℂ) (fun _ => c) deg hn).1
    (add_left_cancel (hB.trans hch'))
  refine ⟨mt (data.hz z).mp hne,?_⟩
  intro r
  unfold chosenTowerCoord
  dsimp only
  rw [dif_pos hy]
  fin_cases r
  · exact hb
  · exact hcoord 0
  · change σ (2 * pivotRatios e 2 y hy 1) = data.Y z
    rw [map_mul,map_ofNat,hcoord]
    change 2 * (data.Y z / 2) = _
    ring
#print axioms chosenTowerCoord_spec
end
end Q484.HeightFull
