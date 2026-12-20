import Q484.JointCrystal.Entry75QuadPoints
import Q484.Crystal.TraceEndRing
import Q484.Crystal.TraceSurjective

namespace Q484.JointCrystal
open Q484.Crystal
variable {k H : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
    [AddCommGroup H] [Nontrivial H]
    (E : WeierstrassCurve k) [E.IsElliptic]

theorem entry75RedFaithful (red : E.toAffine.Point →+ H) (surj : Function.Surjective red)
    (f : AddMonoid.End E.toAffine.Point) (hf : TraceRationalMap f)
    (hz : ∀ P, red (f P) = 0) : f = 0 := by
  classical
  by_contra hn
  haveI := trace_rational_finite f hf hn (trace_two_surjective_auto E.toAffine)
  obtain ⟨A⟩ := trace_atlas E.toAffine
  obtain ⟨u,hu⟩ := (trace_rational_map_iff A A f).mp hf
  obtain ⟨x,hx⟩ := exists_ne (0 : H)
  obtain ⟨P,rfl⟩ := surj x
  obtain ⟨Q,rfl⟩ := trace_surjective A A f u hu P
  exact hx (hz Q)

theorem entry75QuadReduce (a : AddMonoid.End E.toAffine.Point) (ha : TraceRationalMap a)
    (b : AddMonoid.End H) (red : E.toAffine.Point →+ H) (surj : Function.Surjective red)
    (comm : ∀ P, red (a P) = b (red P))
    (t : ℤ) (d : ℕ) (h : ∀ P, b (b P) - t • b P + d • P = 0) :
    ∀ P, (a - (t-1) • 1) (a P) = (a - (d : ℤ) • 1) P := by
  let S := traceEndRing E.toAffine
  have shift (n : ℤ) : a - n • 1 ∈ S := S.sub_mem ha (S.zsmul_mem S.one_mem n)
  have hz : (a - (t-1) • 1) * a - (a - (d : ℤ) • 1) = 0 := by
    apply entry75RedFaithful E red surj
    · exact S.sub_mem (S.mul_mem (shift _) ha) (shift _)
    · intro P
      change red ((a (a P) - (t-1) • a P) - (a P - (d : ℤ) • P)) = 0
      rw [map_sub, map_sub, map_sub, map_zsmul, map_zsmul, comm, comm, sub_eq_zero]
      exact entry75QuadPoints b t d h (red P)
  intro P
  exact DFunLike.congr_fun (sub_eq_zero.mp hz) P

theorem entry75QuadLiftFromReduction (a : AddMonoid.End E.toAffine.Point) (ha : TraceRationalMap a)
    (b : AddMonoid.End H) (red : E.toAffine.Point →+ H) (surj : Function.Surjective red)
    (comm : ∀ P, red (a P) = b (red P))
    (t : ℤ) (d : ℕ) (h : ∀ P, b (b P) - t • b P + d • P = 0) :
    ∀ P, a (a P) - t • a P + d • P = 0 :=
  entry75QuadSpecialize (traceEndRing E.toAffine) a ha b red comm
    (fun f hf => entry75RedFaithful E red surj f hf) t d h

#print axioms entry75QuadReduce
#print axioms entry75QuadLiftFromReduction
end Q484.JointCrystal
