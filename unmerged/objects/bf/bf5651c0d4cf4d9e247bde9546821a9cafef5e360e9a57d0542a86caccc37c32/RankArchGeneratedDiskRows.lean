import Q484.HeightFull.RankArchDiskFrameRows
import Q484.HeightFull.RankArchGeneratedIntegralDisk
import Q484.HeightComplex.RankArchPlaneCast
namespace Q484.HeightFull
open Q484.Height
open Q484.Crystal Q484.HeightDisk Q484.HeightGrid Q484.HeightFull PowerSeries
open scoped Classical
set_option maxHeartbeats 2700000
variable {F L : Type} [Field F] [NumberField F] [DecidableEq F]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (B : WeierstrassCurve.Affine ℤ)
local notation "D" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
local notation "C₀" => WeierstrassCurve.map B (Int.castRingHom F)
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] [Algebra K F]
local notation "J₀" => markedShort (algebraMap ℚ K ((B.c₄ : ℚ)/12)) (algebraMap ℚ K ((B.c₆ : ℚ)/216))
theorem rankArchGeneratedDiskRows [(D).IsElliptic] (W T : PowerSeries ℚ_[p])
    (hw : LongWEquation D W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField D W))
    (σ : F →+* L) [((C₀).map σ).IsElliptic] (W₁ T₁ : PowerSeries ℚ)
    (hw₁ : LongWEquation M W₁)
    (flow₁ : derivative (X*T₁) = PowerSeries.subst (X*T₁) (longField M W₁))
    (q : (M).toAffine.Point →+ ℚ_[p]) (log : (D).toAffine.Point →+ ℚ_[p])
    (same : log.comp (bernardiActualPoint B p) = q)
    (n : ℕ) (law : ∀ X₀ : (D).toAffine.Point,
      ‖log (n • X₀)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ n • X₀ = longGroupPoint D W T (log (n • X₀)))
    (hB : B.Δ ≠ 0) [((J₀).baseChange F).IsElliptic]
    {I V G : Type} [AddCommGroup V] [AddCommGroup G]
    (R : I → (M).toAffine.Point) (ha : ∀ i, n • R i ≠ 0)
    (φ : V ≃+ ((J₀).baseChange F).Point) (π : I → G →+ V) (r : G) (b : I → V)
    (base : ∀ i, φ (b i) = weierstrassBasePoint J₀ F (rankFrameImage B hB K (n • R i)))
    (proj : ∀ i, π i r = b i)
    (hz : ∀ i, ‖algebraMap ℚ_[p] L (q (n • R i))‖ ≤ ((p:ℝ)^6)⁻¹) :
    ∃ H : AddSubgroup ((C₀).map σ).toAffine.Point, ∃ e : parameterDisk p L ≃+ H,
    (∀ r : parameterDisk p L, (e r).val = longGroupPoint ((C₀).map σ)
      (PowerSeries.map (algebraMap ℚ L) W₁) (PowerSeries.map (algebraMap ℚ L) T₁) r.val) ∧
    let s4 := (rankArchPlaneCast K B σ).2.2.1
    let s6 := (rankArchPlaneCast K B σ).2.2.2.1
    let P := rankArchDiskLong ((J₀).baseChange F) σ ((C₀).map σ)
      (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6
    let z := fun i => algebraMap ℚ_[p] L (q (n • R i))
    (∀ i, P (φ (π i r)) = (e ⟨z i,hz i⟩).val) ∧
    (∀ i, P (φ (b i)) = (e ⟨z i,hz i⟩).val) := by
  obtain ⟨H,e,he,_⟩ := rankArchGeneratedIntegralDisk p B σ W₁ T₁ hw₁ flow₁
  obtain ⟨_,_,_,_,_,hu,hZ⟩ := rankArchPlaneFlow B σ (algebraMap ℚ L) W₁ T₁ hw₁ flow₁
  refine ⟨H,e,he,?_⟩
  exact rankArchDiskFrameRows (K := K) p B W T hw hflow σ _ _ hu hZ q log same n law H e he
    hB (rankArchPlaneCast K B σ).2.2.1 (rankArchPlaneCast K B σ).2.2.2.1 R ha φ π r b base proj hz

#print axioms rankArchGeneratedDiskRows
end Q484.HeightFull
