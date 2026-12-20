import Q484.HeightFull.VectorDiskLabelZeta
import Q484.HeightFull.VectorDiskBCompat
import Q484.HeightDisk.ZetaLaw
namespace Q484.HeightDisk
open Q484.Crystal Q484.CrystalFull Q484.Height PowerSeries
open scoped Classical
set_option maxHeartbeats 1800000
variable {k F K : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem vectorDiskLabelFamily (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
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
    (s : JetModelSlopeLaw D E e β)
    (h1 : ‖g E.a₁‖ ≤ 1) (h2 : ‖g E.a₂‖ ≤ 1) (h3 : ‖g E.a₃‖ ≤ 1)
    (h4 : ‖g E.a₄‖ ≤ 1) (h6 : ‖g E.a₆‖ ≤ 1)
    (hw : LongWEquation (E.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (E.map g) W))
    (law : ∀ P Q, b (P+Q) = b P + b Q - longDiskSlope (E.map g) (π P) (π Q))
    {I : Type} (Y P : I → U) (m : I → ℕ) (div : ∀ i, N • Y i = m i • P i)
    (r : I → parameterDisk p K) (hr : ∀ i, π (P i) = (φ (r i)).val)
    (outside : ∀ i, π (Y i) ∉ H)
    (small : ∀ i, ‖b (P i) + longL (E.map g) W T (r i).val‖ ≤ ((p:ℝ)^6)⁻¹) :
    ∃ R₀ : I → D.toAffine.Point, ∀ i, N • R₀ i = 0 ∧ R₀ i ≠ 0 ∧
      let q := longDivisionParam p N cop (r i) (m i)
      let v := (m i:K)*(b (P i) + longL (E.map g) W T (r i).val)/(N:K)
      ‖q.val‖ ≤ ‖(r i).val‖ ∧ ‖v‖ ≤ ((p:ℝ)^6)⁻¹ ∧
      π (Y i) = jetPointMap E g (jetLabelPoint e (R₀ i)) + longGroupPoint (E.map g) W T q.val ∧
      b (Y i) = g (β (R₀ i)) + v - longL (E.map g) W T q.val -
        longDiskSlope (E.map g) (jetPointMap E g (jetLabelPoint e (R₀ i))) (φ q).val := by
  have pos : 0 < N := Nat.pos_of_ne_zero (fun h => cop (h ▸ dvd_zero p))
  have compat := vectorDiskBCompat D E e g pos cardD π surj ker b β s law
  have nonzero := zetaLaw p (E.map g) W T h1 h2 h3 h4 h6 hw hflow
  suffices ex : ∀ i : I, ∃ A : D.toAffine.Point, N • A = 0 ∧ A ≠ 0 ∧
      let q := longDivisionParam p N cop (r i) (m i)
      let v := (m i:K)*(b (P i) + longL (E.map g) W T (r i).val)/(N:K)
      ‖q.val‖ ≤ ‖(r i).val‖ ∧ ‖v‖ ≤ ((p:ℝ)^6)⁻¹ ∧
      π (Y i) = jetPointMap E g (jetLabelPoint e (A)) + longGroupPoint (E.map g) W T q.val ∧
      b (Y i) = g (β (A)) + v - longL (E.map g) W T q.val -
        longDiskSlope (E.map g) (jetPointMap E g (jetLabelPoint e (A))) (φ q).val by
    choose R₀ h using ex
    exact ⟨R₀,h⟩
  intro i
  obtain ⟨hq,hv,a,⟨ha,na,pa,aq,ba,_⟩,_⟩ :=
    vectorDiskLabelZeta D E e g p cop cardD cardK W T H φ agree π surj ker b β compat
      hw hflow law nonzero (Y i) (P i) (m i) (div i) (r i) (hr i) (outside i) (small i)
  rw [aq] at pa
  exact ⟨a.1,ha,na,hq,hv,pa,ba⟩
#print axioms vectorDiskLabelFamily
end Q484.HeightDisk

