import Q484.HeightFull.RankArchDiskFrameRows
import Q484.HeightFull.ChosenJinMove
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
theorem chosenJinBase [(D).IsElliptic] (W T : PowerSeries ℚ_[p])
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
    (φ : V ≃+ ((J₀).baseChange F).Point) (π : I → G →+ V) (r : G)
    (base : ∀ i, φ (π i r) = weierstrassBasePoint J₀ F (rankFrameImage B hB K (n • R i))) :
    let inc := (rankArchDiskLong ((J₀).baseChange F) σ ((C₀).map σ)
      (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6).comp φ.toAddMonoidHom
    let pt := fun i => algebraMap ℚ_[p] L (q (n • R i))
    (∀ i, ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹) ∧
    ∀ i, inc (π i r) = longGroupPoint ((C₀).map σ) U Z (pt i) := by
  intro inc pt
  have hz (i : I) : ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹ := by
    unfold pt
    rw [norm_algebraMap',← same,AddMonoidHom.comp_apply,map_nsmul]
    have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
    exact (law _).1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (by decide)))
  have hh := rankArchDiskFrameRows p B W T hw hflow σ U Z hu hZ q log same n law H e he hB
    s4 s6 R ha φ π r (fun i => π i r) base (fun _ => rfl) hz
  exact ⟨hz,fun i => (hh.1 i).trans (he ⟨pt i,hz i⟩)⟩
#print axioms chosenJinBase
end Q484.Height
