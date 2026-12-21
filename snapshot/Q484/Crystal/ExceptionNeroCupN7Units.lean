import Q484.CrystalFull.TransportLogReduction
import Q484.CrystalFull.TransportTraceClass

namespace Q484.Crystal.NeroFirstCopy
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]

theorem cupN7_dlog_mul (δ : Derivation R T T) (a b c d : T)
    (ha : a*b = 1) (hc : c*d = 1) :
    b*d * δ (a*c) = b * δ a + d * δ c := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  calc
    _ = c*d * (b * δ a) + a*b * (d * δ c) := by ring
    _ = _ := by rw [ha,hc,one_mul,one_mul]

theorem cupN7_units (P : TraceCechBasis R B C T) (δ : Derivation R T T)
    (ex : ∀ x, P.transportResidue (δ x) = 0)
    {I : Ideal T} {J : Ideal R} (h : DividedPowers I) (g : DividedPowers J)
    (hg : g.IsDPMorphism h (algebraMap R T)) (nil : ∀ t ∈ I, IsNilpotent t)
    (y z a b c d r s : T) (hy : y*z = 1) (ha : a*b = 1)
    (hc : c*d = 1) (hr : r*s = 1)
    (l : B) (v : C) (left : b * δ a = algebraMap B T l)
    (right : d * δ c = algebraMap C T v)
    (cong : r*c - y*a ∈ J.map (algebraMap R T)) :
    P.transportResidue (s * δ r) = P.transportResidue (z * δ y) := by
  have e := transport_dlog_reduction δ P.transportResidue ex h g hg nil
    (y*a) (z*b) (r*c) (s*d) 1
    (by rw [mul_mul_mul_comm,hy,ha,one_mul])
    (by rw [mul_mul_mul_comm,hr,hc,one_mul]) (by simpa only [pow_one] using cong)
  rw [Nat.cast_one,one_mul,cupN7_dlog_mul δ r s c d hr hc,
    cupN7_dlog_mul δ y z a b hy ha,left,right,map_add,map_add] at e
  have bd : P.transportResidue (algebraMap B T l - algebraMap C T v) = 0 :=
    P.transport_residue_boundary (l,v)
  rw [map_sub] at bd
  rw [sub_eq_zero.mp bd] at e
  exact add_right_cancel e

end Q484.Crystal.NeroFirstCopy
