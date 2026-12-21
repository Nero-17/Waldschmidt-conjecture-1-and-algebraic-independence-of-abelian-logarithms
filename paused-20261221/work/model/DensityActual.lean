import Q484.JointCrystal.CurveIndependent
import Q484.Height.WeierstrassOpen
import Q484.CMGrid25.Geometry

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine Filter
variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

theorem cm_no_nonzero_row_killing_multiple (P : I → W.Point)
    {C : Type*} [Field C] [CharZero C]
    {A : Type} [AddCommGroup A] [Module C (TensorProduct ℤ ℚ A)]
    (receive : El →+ A)
    (indep : LinearIndependent C (fun i => Q484.Rank.rationalTensor A
      (receive (weierstrassBasePoint W L (P i)))))
    (f : (I → El) →+ El)
    (cm : ∀ i : I, ∃ c : C,
      (∀ z : El, Q484.Rank.rationalTensor A (receive (f (Pi.single i z))) =
        c • Q484.Rank.rationalTensor A (receive z)) ∧
      (c = 0 → ∀ z : El, f (Pi.single i z) = 0))
    (m : ℕ) (hmpos : 0 < m)
    (hkill : f (m • (fun i => weierstrassBasePoint W L (P i))) = 0) : f = 0 := by
  choose c hc hz using cm
  have decomp (y : I → El) : (∑ i, Pi.single i (y i)) = y := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]

  have kill := hkill
  rw [map_nsmul, ← decomp (fun i => weierstrassBasePoint W L (P i)), map_sum] at kill
  have ht := congrArg (Q484.Rank.rationalTensor A) (congrArg receive kill)
  simp only [map_nsmul, map_sum, map_zero, hc] at ht
  rw [← Nat.cast_smul_eq_nsmul C] at ht
  have zero := Fintype.linearIndependent_iff.mp indep c
    ((smul_eq_zero.mp ht).resolve_left (by exact_mod_cast hmpos.ne'))

  apply AddMonoidHom.ext
  intro y
  change f y = 0
  rw [← decomp y, map_sum]
  exact Finset.sum_eq_zero fun i _ => hz i (zero i) _

end Q484.JointCrystal


