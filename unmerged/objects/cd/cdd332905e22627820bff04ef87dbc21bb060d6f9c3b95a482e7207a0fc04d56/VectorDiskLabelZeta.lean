import Q484.HeightFull.VectorDiskLabelPair
import Q484.HeightFull.LongDiskZeta
namespace Q484.HeightDisk
open Q484.Crystal Q484.CrystalFull Q484.Height PowerSeries
open scoped Classical
set_option maxHeartbeats 1800000
variable {k F K : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F]
    [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem vectorDiskLabelZeta (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point) (g : F →+* K)
    [(E.map g).IsElliptic] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] (cop : ¬ p ∣ N)
    (cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (cardK : Nat.card {P : (E.map g).toAffine.Point // N • P = 0} = N^2)
    (W T : PowerSeries K) (H : AddSubgroup (E.map g).toAffine.Point)
    (φ : parameterDisk p K ≃+ H)
    (agree : ∀ q : parameterDisk p K, (φ q).val = longGroupPoint (E.map g) W T q.val)
    {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℚ V]
    (π : U →+ (E.map g).toAffine.Point) (surj : Function.Surjective π) (ker : π.ker ≃+ V)
    (b : U → K) (β : D.toAffine.Point → F)
    (compat : ∀ R A, N • R = 0 → N • A = 0 → A ≠ 0 →
      π R = jetPointMap E g (jetLabelPoint e A) → b R = g (β A))
    (hw : LongWEquation (E.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (E.map g) W))
    (law : ∀ P Q, b (P+Q) = b P + b Q - longDiskSlope (E.map g) (π P) (π Q))
    (nonzero : ∀ q r : K, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ → ‖r‖ ≤ ((p:ℝ)^6)⁻¹ →
      q ≠ 0 → r ≠ 0 → q+r ≠ 0 →
      longL (E.map g) W T (q+r) = longL (E.map g) W T q + longL (E.map g) W T r +
        ((E.map g).toAffine.slope (longPointX (E.map g) W T q) (longPointX (E.map g) W T r)
          (longPointY (E.map g) W T q) (longPointY (E.map g) W T r) + (E.map g).a₁/2))
    (Y P : U) (m : ℕ) (div : N • Y = m • P) (r : parameterDisk p K)
    (hr : π P = (φ r).val) (outside : π Y ∉ H)
    (small : ‖b P + longL (E.map g) W T r.val‖ ≤ ((p:ℝ)^6)⁻¹) :
    let q := longDivisionParam p N cop r m
    let v := (m:K)*(b P + longL (E.map g) W T r.val)/(N:K)
    ‖q.val‖ ≤ ‖r.val‖ ∧ ‖v‖ ≤ ((p:ℝ)^6)⁻¹ ∧
    ∃! a : D.toAffine.Point × parameterDisk p K, N • a.1 = 0 ∧ a.1 ≠ 0 ∧
      π Y = jetPointMap E g (jetLabelPoint e a.1) + longGroupPoint (E.map g) W T a.2.val ∧
      a.2 = q ∧
      b Y = g (β a.1) + v - longL (E.map g) W T q.val - longDiskSlope (E.map g) (jetPointMap E g (jetLabelPoint e a.1)) (φ q).val ∧
      ∃! R : U, N • R = 0 ∧ π R = jetPointMap E g (jetLabelPoint e a.1) := by
  obtain ⟨hz,add⟩ := longDiskZeta (E.map g) W T hw hflow H φ agree nonzero
  exact vectorDiskLabelPair D E e g p cop cardD cardK W T H φ agree π surj ker b β compat
    (fun q => longL (E.map g) W T q.val) hz (longDiskSlope (E.map g)) law add Y P m div r hr outside small
#print axioms vectorDiskLabelZeta
end Q484.HeightDisk
