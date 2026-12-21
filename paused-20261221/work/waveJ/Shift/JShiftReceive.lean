import U07ReceivingAdd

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
theorem receiving_rows_from_neighbors (σ : D →ₐ[K] L) (R : E.points) (Q : E.ambientPoints D)
    (hQ : N • towerPoints K D Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R)
    (i : ℕ) (Y Z : E.ambientPoints L)
    (hY : N • Y = i • restrictPoints E.total (fieldPointArrow K L) R)
    (hZ : N • Z = (i + 1) • restrictPoints E.total (fieldPointArrow K L) R) :
    (∃! v, receivingPoints E σ (label v) + (Z - Y) = receivingPoints E σ Q) ∧
    ∀ (j : ℕ) (W : E.ambientPoints L), N • W = j • restrictPoints E.total (fieldPointArrow K L) R →
      ∃! v, receivingPoints E σ (label v) + j • (Z - Y) = W := by
  apply receiving_rows_add E Ω hM hn avail label hi ho σ R Q hQ (Z - Y)
  rw [smul_sub, hZ, hY, add_smul, one_smul, add_sub_cancel_left]

end Q484.Division
#print axioms Q484.Division.receiving_rows_from_neighbors
