import Q484.SignedFull.CMStopped52
open Q484.Scales
namespace Q484.Signed
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Height Filter MvPolynomial
variable {E : Type} [Field E] [CharZero E]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem cmStopped53 {K : Type} [Field K] [CharZero K]
    {row col : J → I} {e n : ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {v : I → ℂ × ℂ} {z : J → ℂ}
    {y : MarkParam I J → E} (ι : E →ₐ[ℚ] K)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (h : cmPointwise52 row col e n U v z y) :
    ∃ T, HasMarkedGrids T (projectMarks (ι ∘ y)) := by
  have s : CMPhysicalSupply row col (ι ∘ y) :=
    .make ι y rfl e n U v z hn hU (cmStopped52 h)
  exact s.grids

#print axioms cmStopped53
end Q484.Signed
