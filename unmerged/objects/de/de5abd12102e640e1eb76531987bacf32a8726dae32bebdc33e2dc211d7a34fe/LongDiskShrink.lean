import Q484.HeightFull.VectorDiskShrink
import Q484.HeightFull.LongDiskVector
import Q484.HeightDisk.LongGroupEquiv
namespace Q484.HeightDisk
open scoped Classical
open PowerSeries
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2000000
open Filter
theorem longDiskShrink {I G : Type} [Finite I] [AddCommGroup G]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (π : G →+ E.toAffine.Point) (b : G → K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (longAffineSlope E (π a) (π d) + E.a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (P : I → G)
    (small : ∀ i, π (P i) = 0 ∨ ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
      π (P i) = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖) :
    ∃ W T : PowerSeries K, LongWEquation E W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      ∃ H : AddSubgroup E.toAffine.Point, ∃ e : parameterDisk p K ≃+ H,
      (∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val) ∧
      ∃ u : I → parameterDisk p K, (∀ i, π (P i) = (e (u i)).val) ∧
      ∀ r : ℝ, 0 < r → ∀ᶠ k : ℕ in atTop,
      (∀ i, π ((p^k : ℕ) • P i) = (e ((p^k : ℕ) • u i)).val ∧
        ‖(((p^k : ℕ) • u i).val : K)‖ ≤ min r ((p:ℝ)^6)⁻¹ ∧
        ‖b ((p^k : ℕ) • P i) + longL E W T ((p^k : ℕ) • u i).val‖ ≤ min r ((p:ℝ)^6)⁻¹) ∧
      ∀ N : ℕ, ¬ p ∣ N → Nat.Coprime (p^k) N ∧ IsUnit (((p^k : ℕ) : ZMod N)) := by
  obtain ⟨W,T,hw,hflow,H,e,he,hm⟩ := longGroupEquiv p E h1 h2 h3 h4 h6
  let u := fun i => e.symm ⟨π (P i),(hm _).mpr (small i)⟩
  have hu (i) : π (P i) = (e (u i)).val := (congrArg Subtype.val (e.apply_symm_apply ⟨π (P i),(hm _).mpr (small i)⟩)).symm
  refine ⟨W,T,hw,hflow,H,e,he,u,hu,?_⟩
  intro r hr
  obtain ⟨h0,hz⟩ := longDiskZeta E W T hw hflow H e he
    (zetaLaw p E W T h1 h2 h3 h4 h6 hw hflow)
  exact vectorDiskShrinkFamily p H e π b (fun z => longL E W T z.val) h0 (longDiskSlope E)
    (longDiskSlopeLaw E π b law axis) hz P u hu hr
#print axioms longDiskShrink
end Q484.HeightDisk

