import Q484.HeightFull.RankArchGeneratedPlaneValue
import Q484.HeightFull.LongReceiveValue
import Q484.HeightComplex.RankArchDiskLong
import Q484.HeightComplex.RankFrameImage
import Q484.Signed.SigmaGermPoint
namespace Q484.Height
open Q484.Crystal Q484.HeightDisk Q484.HeightGrid Q484.HeightFull PowerSeries
open scoped Classical
set_option maxHeartbeats 2400000
variable {L : Type} [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L]
  [CompleteSpace L] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]

theorem rankArchShortBaseChange
    (E : WeierstrassCurve ℚ_[p]) (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (D : WeierstrassCurve L) (U Z : PowerSeries L)
    (hu : LongWEquation D U)
    (hZ : derivative (X*Z) = PowerSeries.subst (X*Z) (longField D U))
    (hc₄ : algebraMap ℚ_[p] L (E.c₄/12) = D.c₄/12)
    (hc₆ : algebraMap ℚ_[p] L (E.c₆/216) = D.c₆/216)
    (z : ℚ_[p]) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) :
    let f := algebraMap ℚ_[p] L
    f (longShortX E W T z) = longShortX D U Z (f z) ∧
    f (longShortY E W T z) = longShortY D U Z (f z) := by
  intro f
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  obtain ⟨hf,_,hy,_⟩ := longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have eq := longX_equation E W T hw hflow
  have hF := longX_equation_map f _ _ _ D U Z hu hZ hc₄ hc₆ eq.1 eq.2
  have sm (P : PowerSeries ℚ_[p]) (h : UnitBound ((p:ℝ)^2) P) :
      Summable (fun n : ℕ => P.coeff n * z^n) := by
    have ha : Summable (fun n : ℕ => ‖P.coeff n * z^n‖) := h.mem_valueRing hp1 hz
    exact ha.of_norm
  have hx := rankArchHValueMap (K:=L) _ z (sm _ (hf.mono hp1.le (le_self_pow₀ hp1.le (by decide))))
  have hy' := rankArchHValueMap (K:=L) _ z (sm _ hy)
  change f _ = hValue (PowerSeries.map f _) _ at hx hy'
  rw [hF] at hx
  rw [series_y_map,hF] at hy'
  constructor
  · simp only [longShortX,longPointX,sub_add_cancel,map_div₀,map_pow,hx]
    rfl
  · simp only [longShortY,longPointY,map_add,map_mul,map_div₀,map_sub,map_neg,map_ofNat,map_pow,hy']
    dsimp only [f]
    ring

#print axioms rankArchShortBaseChange
end Q484.Height

