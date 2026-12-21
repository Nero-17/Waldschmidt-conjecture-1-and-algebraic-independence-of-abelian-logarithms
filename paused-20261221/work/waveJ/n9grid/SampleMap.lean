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

theorem receiving_sample_map (σ : D →ₐ[K] L) (R : E.points) (Q : E.ambientPoints D)
    (hQ : N • towerPoints K D Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R)
    (i : ℕ) (Y Z : E.ambientPoints L)
    (hY : N • Y = i • restrictPoints E.total (fieldPointArrow K L) R)
    (hZ : N • Z = (i + 1) • restrictPoints E.total (fieldPointArrow K L) R)
    {Row : Type} (j : Row → ℕ) (W : Row → E.ambientPoints L)
    (hw : ∀ r, N • W r = j r • restrictPoints E.total (fieldPointArrow K L) R) :
    ∃ v : Row → I → ZMod N,
      (∀ r, receivingPoints E σ (label (v r)) + j r • (Z - Y) = W r) ∧
      (∀ r s, j r = j s → W r = W s → v r = v s) ∧
      (∀ r, j r = 1 → W r = receivingPoints E σ Q →
        ∀ s, j s = 1 → W s = receivingPoints E σ Q → v r = v s) := by
  have rows := (receiving_rows_from_neighbors E Ω hM hn avail label hi ho σ R Q hQ i Y Z hY hZ).2
  choose v hv using fun r => (rows (j r) (W r) (hw r)).exists
  have agree (r s : Row) (hj : j r = j s) (he : W r = W s) : v r = v s := by
    apply (rows (j r) (W r) (hw r)).unique (hv r)
    rw [hj, he]
    exact hv s
  exact ⟨v, hv, agree, fun r hr hq s hs ht => agree r s (hr.trans hs.symm) (hq.trans ht.symm)⟩

end Q484.Division
#print axioms Q484.Division.receiving_sample_map
