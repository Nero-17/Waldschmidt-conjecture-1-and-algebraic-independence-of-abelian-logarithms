import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstVeluTraceDerivative {H : Type*} [Fintype H] [Zero H] [DecidableEq H]
    (h : H → ℂ) (ζ η X Y : ℂ → ℂ) (a S : ℂ) (ha : a ≠ 0)
    (z : ℂ) (src : ∀ i, HasDerivAt ζ (-X (z + h i)) (z + h i))
    (tgt : HasDerivAt η (-Y (a*z)) (a*z))
    (trace : Y (a*z) = ((∑ i, X (z + h i)) - S) / a^2) :
    HasDerivAt (fun w => η (a*w) - ((∑ i, ζ (w + h i)) -
      (∑ i ∈ Finset.univ.erase (0 : H), ζ (h i)) + S*w) / a) 0 z := by
  have sum (s : Finset H) : HasDerivAt (fun w => ∑ i ∈ s, ζ (w + h i))
      (-(∑ i ∈ s, X (z + h i))) z := by
    induction s using Finset.induction_on with
    | empty => simpa using (hasDerivAt_const z (0 : ℂ))
    | @insert i s hi ih =>
      have term : HasDerivAt (fun w => ζ (w + h i)) (-X (z + h i)) z := by
        simpa only [Function.comp_def,mul_one] using
          (src i).comp z ((hasDerivAt_id' z).add_const (h i))
      simp only [Finset.sum_insert hi,neg_add]
      exact term.add ih
  have left := tgt.comp z ((hasDerivAt_id' z).const_mul a)
  have right := (((sum Finset.univ).sub_const
    (∑ i ∈ Finset.univ.erase (0 : H), ζ (h i))).add
      ((hasDerivAt_id' z).const_mul S)).div_const a
  have both := left.sub right
  have eq : -Y (a*z) * (a*1) - (-(∑ i, X (z + h i)) + S*1) / a = 0 := by
    rw [trace]
    field_simp
    <;> ring
  rw [eq] at both
  exact both

#print axioms firstVeluTraceDerivative
end Q484.Crystal.NeroFirstCopy
