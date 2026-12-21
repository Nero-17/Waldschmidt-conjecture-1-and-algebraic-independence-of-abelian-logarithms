import JShiftReceive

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
theorem receiving_rows_of_torsion_translate (σ : D →ₐ[K] L) (R : E.points) (Q : E.ambientPoints D)
    (hQ : N • towerPoints K D Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R)
    (Z : E.ambientPoints L)
    (hZ : N • Z = restrictPoints E.total (fieldPointArrow K L) R) :
    (∃! v, receivingPoints E σ (label v) + Z = receivingPoints E σ Q) ∧
    ∀ (j : ℕ) (U : E.ambientPoints L), N • U = 0 →
      ∃! v, receivingPoints E σ (label v) + j • Z = U + j • Z := by
  have hY : N • (0 : E.ambientPoints L) =
      (0 : ℕ) • restrictPoints E.total (fieldPointArrow K L) R := by simp
  have hZ' : N • Z =
      ((0 : ℕ) + 1) • restrictPoints E.total (fieldPointArrow K L) R := by simpa using hZ
  obtain ⟨hq, hall⟩ := receiving_rows_from_neighbors
    E Ω hM hn avail label hi ho σ R Q hQ 0 0 Z hY hZ'
  simp only [sub_zero] at hq hall
  refine ⟨hq, ?_⟩
  intro j U hU
  have hW : N • (U + j • Z) =
      j • restrictPoints E.total (fieldPointArrow K L) R := by
    rw [smul_add, hU, zero_add, smul_comm N j Z, hZ]
  exact hall j (U + j • Z) hW

end Q484.Division
