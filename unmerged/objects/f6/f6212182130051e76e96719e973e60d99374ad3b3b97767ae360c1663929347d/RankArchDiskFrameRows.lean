import Q484.HeightFull.RankArchDiskFramePoint
import Q484.Height.WeierstrassAction
namespace Q484.Height
open Q484.Crystal Q484.HeightDisk Q484.HeightGrid Q484.HeightFull PowerSeries
open scoped Classical
set_option maxHeartbeats 2700000
variable {F L : Type} [Field F] [CharZero F] [DecidableEq F]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (B : WeierstrassCurve.Affine ℤ)
local notation "D" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
local notation "C₀" => WeierstrassCurve.map B (Int.castRingHom F)
variable {K : Type} [Field K] [CharZero K] [DecidableEq K] [Algebra K F]
local notation "J₀" => markedShort (algebraMap ℚ K ((B.c₄ : ℚ)/12)) (algebraMap ℚ K ((B.c₆ : ℚ)/216))
theorem rankArchDiskFrameRows [(D).IsElliptic] (W T : PowerSeries ℚ_[p])
    (hw : LongWEquation D W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField D W))
    (σ : F →+* L) [((C₀).map σ).IsElliptic] (U Z : PowerSeries L)
    (hu : LongWEquation ((C₀).map σ) U)
    (hZ : derivative (X*Z) = PowerSeries.subst (X*Z) (longField ((C₀).map σ) U))
    (q : (M).toAffine.Point →+ ℚ_[p]) (log : (D).toAffine.Point →+ ℚ_[p])
    (same : log.comp (bernardiActualPoint B p) = q)
    (n : ℕ) (law : ∀ X₀ : (D).toAffine.Point,
      ‖log (n • X₀)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ n • X₀ = longGroupPoint D W T (log (n • X₀)))
    (H : AddSubgroup ((C₀).map σ).toAffine.Point) (e : parameterDisk p L ≃+ H)
    (he : ∀ r : parameterDisk p L, (e r).val = longGroupPoint ((C₀).map σ) U Z r.val)
    (hB : B.Δ ≠ 0) [((J₀).baseChange F).IsElliptic]
    (s4 : σ ((J₀).baseChange F).a₄ = -((C₀).map σ).c₄/48)
    (s6 : σ ((J₀).baseChange F).a₆ = -((C₀).map σ).c₆/864)
    {I V G : Type} [AddCommGroup V] [AddCommGroup G]
    (R : I → (M).toAffine.Point) (ha : ∀ i, n • R i ≠ 0)
    (φ : V ≃+ ((J₀).baseChange F).Point) (π : I → G →+ V) (r : G) (b : I → V)
    (base : ∀ i, φ (b i) = weierstrassBasePoint J₀ F (rankFrameImage B hB K (n • R i)))
    (proj : ∀ i, π i r = b i)
    (hz : ∀ i, ‖algebraMap ℚ_[p] L (q (n • R i))‖ ≤ ((p:ℝ)^6)⁻¹) :
    let P := rankArchDiskLong ((J₀).baseChange F) σ ((C₀).map σ)
      (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6
    let z := fun i => algebraMap ℚ_[p] L (q (n • R i))
    (∀ i, P (φ (π i r)) = (e ⟨z i,hz i⟩).val) ∧
    (∀ i, P (φ (b i)) = (e ⟨z i,hz i⟩).val) := by
  intro P z
  have xy (a : (J₀).Point) (hn : a ≠ 0) :
      weierstrassBasePoint J₀ F a ≠ 0 ∧
      markedX (weierstrassBasePoint J₀ F a) = algebraMap K F (markedX a) ∧
      markedY (weierstrassBasePoint J₀ F a) = algebraMap K F (markedY a) := by
    cases a with
    | zero => exact (hn rfl).elim
    | some x y h =>
      refine ⟨fun h => ?_,rfl,?_⟩
      · change WeierstrassCurve.Affine.Point.some _ _ _ = .zero at h
        contradiction
      · change 2 * algebraMap K F y = algebraMap K F (2*y)
        rw [map_mul,map_ofNat]
  have eq (i : I) : P (φ (b i)) = (e ⟨z i,hz i⟩).val := by
    rw [base]
    obtain ⟨hn,hx,hy⟩ := xy _ ((map_ne_zero_iff _ (rankFrameImage_injective B hB K)).mpr (ha i))
    refine rankArchDiskFramePoint p B W T hw hflow σ U Z hu hZ q log same n law (R i) (ha i)
      H e he (hz i) _ (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6 _ hn ?_ ?_
    · rw [hx,rankFrameImage_X B hB K _ (ha i)]
      exact map_ratCast (algebraMap K F) _
    · rw [hy,rankFrameImage_Y B hB K _ (ha i)]
      exact map_ratCast (algebraMap K F) _
  exact ⟨fun i => by rw [proj]; exact eq i,eq⟩

#print axioms rankArchDiskFrameRows
end Q484.Height

