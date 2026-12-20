import Q484.HeightFull.LongDiskSlope
import Q484.HeightDisk.ZetaNeg
namespace Q484.HeightDisk
open PowerSeries
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [DecidableEq K] {p : ℕ}
set_option maxHeartbeats 1800000
theorem longDiskZeta (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = subst (X*T) (longField E W))
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk p K ≃+ H)
    (he : ∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val)
    (nonzero : ∀ q r : K, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ → ‖r‖ ≤ ((p:ℝ)^6)⁻¹ →
      q ≠ 0 → r ≠ 0 → q+r ≠ 0 →
      longL E W T (q+r) = longL E W T q + longL E W T r +
        (E.toAffine.slope (longPointX E W T q) (longPointX E W T r)
          (longPointY E W T q) (longPointY E W T r) + E.a₁/2)) :
    longL E W T 0 = 0 ∧ ∀ u v : parameterDisk p K,
      longL E W T (u+v).val = longL E W T u.val + longL E W T v.val +
        longDiskSlope E (e u).val (e v).val := by
  have h0 : longL E W T 0 = 0 := by
    have h := zetaNeg E W T hw hflow 0
    rw [neg_zero] at h
    linear_combination h / 2
  refine ⟨h0,?_⟩
  intro u v
  have ez (t : parameterDisk p K) : (e t).val = 0 ↔ t.val = 0 := by
    constructor
    · intro h
      have ht : t = 0 := e.injective (by rw [map_zero]; exact Subtype.ext h)
      rw [ht]; rfl
    · intro h
      have ht : t = 0 := Subtype.ext h
      rw [ht,map_zero]; rfl
  have es : (e u).val + (e v).val = 0 ↔ u.val + v.val = 0 := by
    simpa only [map_add,AddSubgroup.coe_add] using ez (u+v)
  rw [AddSubgroup.coe_add,longDiskSlope]
  split
  · rename_i h
    rcases h with a|a|a
    · rw [(ez u).mp a,zero_add,h0,zero_add,add_zero]
    · rw [(ez v).mp a,add_zero,h0,add_zero,add_zero]
    · rw [eq_neg_of_add_eq_zero_left (es.mp a),neg_add_cancel,h0,zetaNeg E W T hw hflow,neg_add_cancel,add_zero]
  · rename_i h
    push Not at h
    have nu := mt (ez u).mpr h.1
    have nv := mt (ez v).mpr h.2.1
    rw [nonzero _ _ u.property v.property nu nv (mt es.mpr h.2.2)]
    have point (t : parameterDisk p K) (ht : (e t).val ≠ 0) :
        ∃ h : E.toAffine.Nonsingular (longPointX E W T t.val) (longPointY E W T t.val),
          (e t).val = .some _ _ h := by
      rw [he,longGroupPoint] at ht ⊢
      split
      · rename_i hc
        exact ⟨WeierstrassCurve.Affine.equation_iff_nonsingular.mp hc.2,rfl⟩
      · rename_i hc
        exact (ht (dif_neg hc)).elim
    obtain ⟨_,eu⟩ := point u h.1
    obtain ⟨_,ev⟩ := point v h.2.1
    rw [eu,ev]
    rfl
#print axioms longDiskZeta
end Q484.HeightDisk



