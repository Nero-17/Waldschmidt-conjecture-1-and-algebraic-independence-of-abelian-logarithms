import Q484.HeightFull.LongSlopeShort
import Q484.CrystalFull.JetModelSlopePeriod
namespace Q484.Height
open Q484.HeightDisk Q484.Crystal Q484.CrystalFull
variable {k K : Type} [Field k] [DecidableEq k] [Field K] [CharZero K] [DecidableEq K]
    (D : WeierstrassCurve k) (E : WeierstrassCurve K) [E.IsElliptic] {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (b : D.toAffine.Point → K)

theorem jetLongSlope (law : JetModelSlopeLaw D E e b) (P Q : D.toAffine.Point)
    (hp : N • P = 0) (hq : N • Q = 0)
    (np : P ≠ 0) (nq : Q ≠ 0) (hne : P ≠ Q) (ho : P ≠ -Q) :
    b P + b Q - b (P+Q) = longDiskSlope E (jetLabelPoint e P) (jetLabelPoint e Q) := by
  have sep := (trace_slope_coordinate D.toAffine Q P nq np hne ho).symm
  have dif := jetModelSlope_sep D E e P Q hp hq np nq sep
  have nz (U : D.toAffine.Point) (h : N • U = 0) (n : U ≠ 0) : jetLabelPoint e U ≠ 0 := by
    rw [jetLabelPoint_val e U h]
    intro he
    have eq : e.symm ⟨U,h⟩ = 0 := Subtype.ext he
    exact n (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  have ne : jetLabelPoint e P ≠ jetLabelPoint e Q := fun h => dif (by rw [h])
  have opp : jetLabelPoint e P ≠ -jetLabelPoint e Q := fun h =>
    dif.symm ((trace_slope_coordinate_iff E.toAffine _ _ (nz Q hq nq) (nz P hp np)).mpr (.inr h))
  obtain ⟨u,v,r,s,t,h₁,h₂,h₃,h₄⟩ := law P Q hp hq np nq sep
  exact (show b P + b Q - b (P+Q) = t-r-s by linear_combination h₁ + h₂ - h₃).trans
    (h₄.trans (longDiskSlopeShort E _ _ (nz P hp np) (nz Q hq nq) ne opp).symm)
#print axioms jetLongSlope
end Q484.Height
