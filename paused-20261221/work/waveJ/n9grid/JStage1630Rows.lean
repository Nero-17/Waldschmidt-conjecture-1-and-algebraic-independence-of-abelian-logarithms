import JStage1625Marked
import RowQ
import GridQ
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

variable {I K L : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    [NontriviallyNormedField L] [Algebra K L] (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] {d : ℕ}
open Q484.Division Q484.Readout
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra Ω L] [IsScalarTower K Ω L]
open MvPolynomial
open Q484.Local

theorem markedBlocksRowBounds {N : ℕ} [NeZero N] (prime : ¬ p ∣ N)
    (D : IntermediateField K Ω) (Q : fieldRows E.total D)
    (label : (Fin d → ZMod N) →+ fieldRows E.total D) (σ : D →ₐ[K] L)
    (exp : (Fin d → L) → E.ambientPoints L) (h0 : exp 0 = 0)
    (v : Fin d → L) (i : I) (c : ℝ)
    (V : E.total.left.Opens) {J : Type} (X : J → Γ(E.total.left,V)) (H : ℝ)
    (disk : ∀ T : E.ambientPoints L, N • T = 0 →
      inChart ((projectAmbient E L T).toMul.left ≫ f) i →
      ∀ t : L, ‖t‖ ≤ 1 → rowBound E V X H (T + exp (t • v)))
    (x : FullGrid (Fin d) N × Option (Fin d) → Fin d → ZMod N)
    (rows : ∀ r : FullGrid (Fin d) N × Option (Fin d),
        receivingPoints E σ (gridBlock Q label r.1 r.2) =
          receivingPoints E σ (label (x r)) +
            exp ((((r.2.elim r.1.1.val (fun _ => 0) : ℕ) : L) / (N : L)) • v) ∧
        (inChart ((projectAmbient E L (receivingPoints E σ (label (x r)))).toMul.left ≫ f) i →
          separatedAt E f i c (receivingPoints E σ (label (x r))) ∧
          separatedAt E f i c (receivingPoints E σ (gridBlock Q label r.1 r.2))))
    (r : FullGrid (Fin d) N) (j : Option (Fin d))
    (chart : inChart ((projectAmbient E L
      (receivingPoints E σ (label (x (r,j))))).toMul.left ≫ f) i) :
    rowBound E V X H (receivingPoints E σ (label (x (r,j)))) ∧
    rowBound E V X H (receivingPoints E σ (gridBlock Q label r j)) := by
  have torsion : N • receivingPoints E σ (label (x (r,j))) = 0 := by
    rw [← map_nsmul, kummer_label_torsion, map_zero]
  have h := disk _ torsion (((rows (r,j)).2 chart).1.1)
  have base := h 0 (by simp)
  rw [zero_smul, h0, add_zero] at base
  refine ⟨base,?_⟩
  cases j with
  | some a =>
    have he : receivingPoints E σ (gridBlock Q label r (some a)) =
        receivingPoints E σ (label (x (r,some a))) := by
      simpa [Option.elim,h0] using (rows (r,some a)).1
    rw [he]
    exact base
  | none =>
    have he : receivingPoints E σ (gridBlock Q label r none) =
        receivingPoints E σ (label (x (r,none))) + exp (((r.1.val : L) / N) • v) :=
      (rows (r,none)).1
    rw [he]
    apply h
    have hu : ‖(N : L)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] L) N, norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr prime)
    rw [norm_div, hu, div_one]
    exact (local_norm p L).2.2.2 r.1.val
end
end Q484.Main
