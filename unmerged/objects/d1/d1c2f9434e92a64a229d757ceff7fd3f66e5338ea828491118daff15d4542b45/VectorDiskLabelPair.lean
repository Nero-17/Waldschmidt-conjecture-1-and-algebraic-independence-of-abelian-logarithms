import Q484.HeightFull.LongDivisionLabel
import Q484.HeightFull.VectorDiskExplicit
namespace Q484.HeightDisk
open Q484.Crystal Q484.CrystalFull Q484.Height PowerSeries
open scoped Classical
set_option maxHeartbeats 1800000
variable {k F K : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F]
    [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem vectorDiskLabelPair (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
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
    (ζ : parameterDisk p K → K) (ζ₀ : ζ 0 = 0)
    (slope : (E.map g).toAffine.Point → (E.map g).toAffine.Point → K)
    (law : ∀ P Q, b (P+Q) = b P + b Q - slope (π P) (π Q))
    (zlaw : ∀ u v, ζ (u+v) = ζ u + ζ v + slope (φ u).val (φ v).val)
    (Y P : U) (m : ℕ) (div : N • Y = m • P) (r : parameterDisk p K)
    (hr : π P = (φ r).val) (outside : π Y ∉ H)
    (small : ‖b P + ζ r‖ ≤ ((p:ℝ)^6)⁻¹) :
    let q := longDivisionParam p N cop r m
    let v := (m:K)*(b P + ζ r)/(N:K)
    ‖q.val‖ ≤ ‖r.val‖ ∧ ‖v‖ ≤ ((p:ℝ)^6)⁻¹ ∧
    ∃! a : D.toAffine.Point × parameterDisk p K, N • a.1 = 0 ∧ a.1 ≠ 0 ∧
      π Y = jetPointMap E g (jetLabelPoint e a.1) + longGroupPoint (E.map g) W T a.2.val ∧
      a.2 = q ∧
      b Y = g (β a.1) + v - ζ q - slope (jetPointMap E g (jetLabelPoint e a.1)) (φ q).val ∧
      ∃! R : U, N • R = 0 ∧ π R = jetPointMap E g (jetLabelPoint e a.1) := by
  intro q v
  obtain ⟨hq,hv,R,⟨kill,nz,py,byR⟩,_⟩ :=
    vectorDiskExplicit p H φ π surj ker b ζ ζ₀ slope law zlaw N cop Y P m div r hr outside small
  have eq : N • π Y = m • (φ r).val := by rw [← map_nsmul,div,map_nsmul,hr]
  have mem : N • π Y ∈ H := eq.symm ▸ H.nsmul_mem (φ r).property m
  obtain ⟨a,⟨ha,na,pa⟩,unique⟩ :=
    longDivisionLabel D E e g p cop cardD cardK W T H φ agree (π Y) mem outside
  have pe := pa
  rw [← agree] at pe
  have ka : N • (π Y - (φ a.2).val) = 0 := by
    rw [pe,add_sub_cancel_right,jetLabelPoint_val e _ ha,← map_nsmul,
      (e.symm ⟨a.1,ha⟩).property,map_zero]
  have aq : a.2 = q := (longDivisionExplicit p N cop r H φ m (π Y) eq outside).2.2.2.2 a.2 ka
  rw [aq] at pe
  have pr : π R = jetPointMap E g (jetLabelPoint e a.1) := add_right_cancel (py.symm.trans pe)
  refine ⟨hq,hv,a,⟨ha,na,pa,aq,?_,?_⟩,fun c hc => unique c ⟨hc.1,hc.2.1,hc.2.2.1⟩⟩
  · rw [compat R a.1 kill ha na pr,pr] at byR
    exact byR
  · have pos : 0 < N := Nat.pos_of_ne_zero (fun h => cop (h ▸ dvd_zero p))
    have tr : N • π R = 0 := by rw [← map_nsmul,kill,map_zero]
    obtain ⟨S,_,us⟩ := vectorDiskLift π surj ker N pos (π R) tr
    refine ⟨R,⟨kill,pr⟩,?_⟩
    intro X hx
    exact (us X ⟨hx.2.trans pr.symm,hx.1⟩).trans (us R ⟨rfl,kill⟩).symm
#print axioms vectorDiskLabelPair
end Q484.HeightDisk

