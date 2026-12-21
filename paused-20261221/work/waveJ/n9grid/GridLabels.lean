import JShiftReceive
import GridY

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K D L : Type} [Field K] [Field D] [Field L]
    [Algebra K D] [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω L] [IsScalarTower K Ω L]
    [IsAlgClosed Ω] [CharZero Ω] [CharZero L] {N : ℕ}
    [Algebra D Ω] [IsScalarTower K D Ω] {d : ℕ} [NeZero N]
    (hM : A.MilneFiniteFlat) (hn : 0 < N)
    (avail : ∀ b : E.ambientPoints Ω, N • b = 0 →
      ∃ a : E.ambientPoints D, towerPoints K D Ω E.total a = b)
    (label : (Fin d → ZMod N) →+ E.ambientPoints D)
    (hi : Function.Injective label)
    (ho : ∀ a : E.ambientPoints D, N • a = 0 → ∃ v, label v = a)

include hM hn avail hi ho

theorem receiving_full_grid_labels (σ : D →ₐ[K] L) (R : E.points) (Q : E.ambientPoints D)
    (hQ : N • towerPoints K D Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R)
    (Z : E.ambientPoints L)
    (hZ : N • Z = restrictPoints E.total (fieldPointArrow K L) R) :
    ∃ v : FullGrid (Fin d) N → Fin d → ZMod N,
      ∀ x, receivingPoints E σ (label (v x)) + x.1.val • Z =
        receivingPoints E σ (gridBlock Q label x none) := by
  have rows := receiving_rows_add E Ω hM hn avail label hi ho σ R Q hQ Z hZ
  obtain ⟨u, hu, _⟩ := rows.1
  have hrec : N • receivingPoints E σ Q =
      restrictPoints E.total (fieldPointArrow K L) R := by
    rw [← hu, smul_add, ← map_nsmul, kummer_label_torsion, map_zero, zero_add, hZ]
  choose v hv using fun x : FullGrid (Fin d) N =>
    (rows.2 x.1.val _ (Q484.Main.gridSampleY E σ R Q label hrec x)).exists
  exact ⟨v, hv⟩

end Q484.Division
#print axioms Q484.Division.receiving_full_grid_labels

