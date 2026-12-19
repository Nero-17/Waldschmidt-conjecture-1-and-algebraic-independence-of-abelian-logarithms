import Q484.HeightDisk.LongGroupEquiv
import Q484.Crystal.AffineChart
import Q484.HeightFull.LongReceiveValue
import Q484.HeightDisk.DiskValue
namespace Q484.Height
open Q484.HeightDisk Q484.Crystal PowerSeries Q484.HeightGrid
open scoped Classical
variable {A F L : Type} [AddCommGroup A] [Field F] [NontriviallyNormedField L]
  [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
set_option maxHeartbeats 2200000

theorem rankArchTorusMarkValue (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (E : WeierstrassCurve L) [E.IsElliptic] (W Z : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (PowerSeries.X*Z) = PowerSeries.subst (PowerSeries.X*Z) (longField E W))
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk prime L ≃+ H)
    (he : ∀ q : parameterDisk prime L, (e q).val = longGroupPoint E W Z q.val)
    (q : L) (hq : ‖q‖ ≤ ((prime:ℝ)^6)⁻¹)
    (P : A →+ E.toAffine.Point) (σ : F →+* L) (x y : A → F) (c : A)
    (mark : c ≠ 0) (eq : P c = (e ⟨q,hq⟩).val)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords E.toAffine (P u) false + E.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords E.toAffine (P u) true +
      E.a₁*affineCoords E.toAffine (P u) false + E.a₃)
    (nq : q ≠ 0) :
    let M := longX W⁻¹ Z E.b₂
    let s := -2*x c/y c
    σ s ≠ 0 ∧ σ s = q*hValue (sSeries M) q ∧
    σ (x c) = hValue M q / q^2 ∧ σ (y c) = (-2)*hValue (ySeries M) q / q^3 := by
  intro M s
  have eqn : E.toAffine.Equation (longPointX E W Z q) (longPointY E W Z q) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    linear_combination (longPoint prime E W Z h1 h2 h3 h4 h6 hw hflow q hq nq).1
  have ep : P c = longGroupPoint E W Z q := eq.trans (he ⟨q,hq⟩)
  rw [longGroupPoint_some E W Z q nq eqn] at ep
  obtain ⟨hs,ax,ay,_⟩ := longReceiveValue prime E W Z h1 h2 h3 h4 h6 hw hflow q hq nq
  have hxq : σ (x c) = hValue M q / q^2 := by rw [hx c mark,ep]; exact ax.symm
  have hyq : σ (y c) = (-2)*hValue (ySeries M) q / q^3 := by rw [hy c mark,ep]; exact ay.symm
  have scale : σ s = q*hValue (sSeries M) q := by
    unfold s
    rw [map_div₀,map_mul,map_neg,map_ofNat,hxq,hyq]
    exact hs.symm
  refine ⟨?_,scale,hxq,hyq⟩
  rw [scale]
  refine mul_ne_zero nq (norm_ne_zero_iff.mp ?_)
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients prime E W Z h1 h2 h3 h4 h6 hw hflow
  obtain ⟨_,_,_,hu,_⟩ := longUnits prime W⁻¹ Z E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb
  have hp2 : 2 ≤ (prime:ℝ) := by exact_mod_cast hp.out.two_le
  unfold M
  rw [(hu.disk hp2 (by decide : 2 ≤ 5)).1.norm_hValue hq]
  exact one_ne_zero
#print axioms rankArchTorusMarkValue
end Q484.Height
