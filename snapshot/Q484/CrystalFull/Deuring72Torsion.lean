import Q484.Crystal.TraceCount

namespace Q484.Crystal
universe u v

theorem deuring72_torsion_card {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
    (E : WeierstrassCurve K) (n : ℕ) (hn : 0 < n)
    (hK : Nat.card {P : E.toAffine.Point // n • P = 0} = n^2)
    (hL : Nat.card {Q : (E.map (algebraMap K L)).toAffine.Point // n • Q = 0} = n^2)
    (Q : (E.map (algebraMap K L)).toAffine.Point) (hQ : n • Q = 0) :
    ∃ P : E.toAffine.Point, n • P = 0 ∧ traceKernelPoint E L P = Q := by
  letI : Finite {R : (E.map (algebraMap K L)).toAffine.Point // n • R = 0} :=
    Nat.finite_of_card_ne_zero (hL.trans_ne (pow_ne_zero 2 hn.ne'))
  let f : {P : E.toAffine.Point // n • P = 0} →
      {R : (E.map (algebraMap K L)).toAffine.Point // n • R = 0} := fun P =>
    ⟨traceKernelPoint E L P.val, by
      change n • traceKernelPoint E L P.val = 0
      rw [← traceKernelPointHom_apply, ← map_nsmul, P.property, map_zero]⟩
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (trace_kernel_point_injective E L (congrArg Subtype.val eq))
  have surj := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,hK.trans hL.symm⟩).2
  obtain ⟨P,eq⟩ := surj ⟨Q,hQ⟩
  exact ⟨P.val,P.property,congrArg Subtype.val eq⟩

theorem deuring72_torsion {K L : Type u} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] [IsAlgClosed K] [IsAlgClosed L] [CharZero K] [CharZero L]
    (count : TraceTorsionCount.{u} 0) (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (hn : 0 < n) (Q : (E.map (algebraMap K L)).toAffine.Point) (hQ : n • Q = 0) :
    ∃ P : E.toAffine.Point, n • P = 0 ∧ traceKernelPoint E L P = Q := by
  have hp : ¬ 0 ∣ n := by simpa only [zero_dvd_iff] using hn.ne'
  exact deuring72_torsion_card E n hn (count K E n hn hp)
    (count L (E.map (algebraMap K L)) n hn hp) Q hQ

end Q484.Crystal
