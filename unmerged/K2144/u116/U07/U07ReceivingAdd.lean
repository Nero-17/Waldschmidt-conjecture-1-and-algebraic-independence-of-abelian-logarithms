import Q484.Division.ReceivingSplit

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K D L : Type} [Field K] [Field D] [Field L]
    [Algebra K D] [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω L] [IsScalarTower K Ω L]
    [IsAlgClosed Ω] [CharZero Ω] [CharZero L] {N : ℕ}
    [Algebra D Ω] [IsScalarTower K D Ω] {I : Type} [Fintype I]
    (hM : A.MilneFiniteFlat) (hn : 0 < N)
    (avail : ∀ b : E.ambientPoints Ω, N • b = 0 →
      ∃ a : E.ambientPoints D, towerPoints K D Ω E.total a = b)
    (label : (I → ZMod N) →+ E.ambientPoints D)
    (hi : Function.Injective label)
    (ho : ∀ a : E.ambientPoints D, N • a = 0 → ∃ v, label v = a)

include hM hn avail hi ho

/-- The same labels work for the marked division point and every row over jR. -/
theorem receiving_rows_add (σ : D →ₐ[K] L) (R : E.points) (Q : E.ambientPoints D)
    (hQ : N • towerPoints K D Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R)
    (z : E.ambientPoints L) (hz : N • z = restrictPoints E.total (fieldPointArrow K L) R) :
    (∃! v, receivingPoints E σ (label v) + z = receivingPoints E σ Q) ∧
    ∀ (j : ℕ) (Y : E.ambientPoints L), N • Y = j • restrictPoints E.total (fieldPointArrow K L) R →
      ∃! v, receivingPoints E σ (label v) + j • z = Y := by
  simpa only [eq_sub_iff_add_eq] using
    (receiving_rows E Ω hM hn avail label hi ho σ R Q hQ z hz)

end Q484.Division
#print axioms Q484.Division.receiving_rows_add
