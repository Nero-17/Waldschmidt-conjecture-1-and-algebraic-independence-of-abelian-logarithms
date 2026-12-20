import Q484.SingleCrystal.ChainResidueBasis
import Q484.SingleCrystal.ChainResidueEdges
import Q484.SingleCrystal.ChainResidueDomainIntegral

namespace Q484.Height.FW
open MeasureTheory Set

theorem chainResidueZero {P : Periods} {U : Finset ℂ} {H : ℂ → ℂ}
    (a b : ℝ) (V : Finset ℂ) (G L : ℂ → ℂ)
    (per : ∀ k x, offMarks P U x → H (x + period P k) = H x)
    (inside : ∀ x ∈ V, x ∈ residueDomain P a b)
    (free : ∀ z, (residueCoord P z).1 ∈ Icc a (a+1) → (residueCoord P z).2 ∈ Icc b (b+1) →
      z ∉ V → offMarks P U z)
    (eq : ∀ z, z ∉ residueDomain P a b → G z = H z)
    (hc : Continuous L)
    (diff : ∀ z, (residueCoord P z).1 ∈ Icc a (a+1) → (residueCoord P z).2 ∈ Icc b (b+1) →
      ContDiffAt ℝ 1 G z ∧ fderiv ℝ G z 1 + Complex.I * fderiv ℝ G z Complex.I = L z) :
    (∫ z in residueDomain P a b, L z) = 0 := by
  obtain ⟨hb, ha, box⟩ := chainResidueEdges a b V G per inside free eq
  let c := (residueCoord P).symm (a,b)
  have hd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :=
    diff (c + x • P.a + y • P.b) (box x hx y hy).1 (box x hx y hy).2
  apply chainResidueDomain P a b L hc
  refine Eq.trans ?_ (Q484.JointCrystal.chainResidueBasis P G c
    (fun x hx y hy => (hd x hx y hy).1) hb ha)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro y hy
  have hz : (residueCoord P).symm (a+x,b+y) = c + x • P.a + y • P.b := by
    simp only [c, residueCoord_symm, Complex.real_smul, Complex.ofReal_add]
    ring
  exact (congrArg L hz).trans (hd x hx y hy).2.symm

#print axioms chainResidueZero
end Q484.Height.FW
