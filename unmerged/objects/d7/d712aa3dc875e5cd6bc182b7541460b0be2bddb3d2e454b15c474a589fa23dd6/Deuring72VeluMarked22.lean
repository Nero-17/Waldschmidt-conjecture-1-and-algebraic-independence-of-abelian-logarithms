import Q484.CrystalFull.Deuring72VeluActual22

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve

theorem deuring72_velu_rigid22 {k : Type*} [Field k] [CharP k 2]
    (v : VariableChange k) (x y z b : k) (hne : x ≠ z)
    (hx : traceChangeX v x = x) (hz : traceChangeX v z = z)
    (hy : traceChangeY v x y = y) (hb : traceChangeY v z b = b) : v = 1 := by
  unfold traceChangeX at hx hz
  unfold traceChangeY at hy hb
  have h : ((↑(v.u⁻¹) : k)^2 - 1) * (x-z) = 0 := by
    linear_combination hx - hz
  have hsq := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne))
  have hu : (↑(v.u⁻¹) : k) = 1 := by
    have htwo : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
    have hzero : ((↑(v.u⁻¹) : k) - 1)^2 = 0 := by
      rw [sub_sq, hsq, htwo, zero_mul, zero_mul, sub_zero, one_pow, one_add_one_eq_two, htwo]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hu' : v.u = 1 := inv_eq_one.mp (Units.ext hu)
  simp only [hu,one_pow,one_mul] at hx hy hb
  have hr : v.r = 0 := by linear_combination -hx
  have hs : v.s * (x-z) = 0 := by linear_combination hb - hy
  have hs' := (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hne)
  have ht : v.t = 0 := by
    rw [hs',zero_mul,sub_zero] at hy
    linear_combination -hy
  ext <;> simp [VariableChange.one_def, hu', hr, hs', ht]

#print axioms deuring72_velu_rigid22
theorem deuring72_velu_marked22 {L k : Type*} [Field L] [DecidableEq L]
    [IsAlgClosed L] [Infinite L] [Field k] [CharP k 2] [DecidableEq k]
    (C : ValuationSubring L) (t : C →+* k)
    (F V : WeierstrassCurve L) [F.IsElliptic] [V.IsElliptic]
    (Y : WeierstrassCurve k) [Y.IsElliptic]
    (u : F.toAffine.Point →+ Y.toAffine.Point) (r : V.toAffine.Point →+ Y.toAffine.Point)
    (ru : TracePointResidue (B := ↥C) C.toSubring.subtype t F Y u)
    (rv : TracePointResidue (B := ↥C) C.toSubring.subtype t V Y r)
    (sur : Function.Surjective u)
    (α : AddMonoid.End Y.toAffine.Point)
    (ns : ∀ n : ℤ, α ≠ (n : AddMonoid.End Y.toAffine.Point)) (m : ℤ)
    (q : F.toAffine.Point →+ V.toAffine.Point) (rat : TraceRationalMap q)
    (away : ∀ x, α (u x) + m • u x ≠ 0 → r (q x) = α (u x) + m • u x)
    (w : VariableChange C) (x y z b : k) (hne : x ≠ z)
    (hx : traceChangeX (w.map t) x = x) (hz : traceChangeX (w.map t) z = z)
    (hy : traceChangeY (w.map t) x y = y) (hb : traceChangeY (w.map t) z b = b)
    (he : w.map C.toSubring.subtype • V = F) :
    ∃ γ : AddMonoid.End F.toAffine.Point, TraceRationalMap γ ∧
      ∀ x, u (γ x) = α (u x) := by
  exact deuring72_velu_actual22 C t F V Y u r ru rv sur α ns m q rat away w
    (deuring72_velu_rigid22 (w.map t) x y z b hne hx hz hy hb) he

#print axioms deuring72_velu_marked22
end Q484.CrystalFull
