import Q484.Unnumbered.AppASubIndexActualN6
import Q484.Unnumbered.AppAComplexDistanceN6

namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare Module
local notation "Idx" => Fin 3 × Fin 3
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

variable {κ : Type} [Fintype κ] {n : ℕ}
    (W : Submodule ℚ (Idx → ℚ)) (b : Basis (Fin n) ℤ (lattice W))
    (T : AddSubgroup (lattice W)) (t : Basis (Fin n) ℤ T)
    (e : Option κ ≃ Idx)

theorem u27_sublattice_range :
    (appAEuclideanMapN6 (fun j i => (t j).val.val (e i))).range =
      (appAEuclideanMapN6 (fun j i => (b j).val (e i))).range := by
  classical
  let A := appAEuclideanMapN6 (fun j i => (t j).val.val (e i))
  let B := appAEuclideanMapN6 (fun j i => (b j).val (e i))
  change A.range = B.range
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro s hs
    have zero (r : Idx) : ∑ j, s j * ((t j).val.val r : ℂ) = 0 := by
      obtain ⟨i,rfl⟩ := e.surjective r
      exact congrArg (fun y : EuclideanSpace ℂ (Option κ) => y i) hs
    funext j
    have all : ∀ i, s i = 0 := by
      apply Fintype.linearIndependent_iff.mp (appASubBasisN6 W T t) s
      apply LinearMap.ext
      intro x
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,integralForm_apply,
        smul_eq_mul,Finset.mul_sum,← mul_assoc,LinearMap.zero_apply]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul,zero]
    exact all j
  have col (j : Fin n) (r : Idx) :
      ∑ l, (b.repr (t j).val l : ℂ) * ((b l).val r : ℂ) = ((t j).val.val r : ℂ) := by
    have eq := congrArg (fun z : lattice W => z.val r) (b.sum_repr (t j).val)
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,
      Pi.smul_apply,smul_eq_mul] at eq
    exact_mod_cast eq
  have inc : A.range ≤ B.range := by
    rintro _ ⟨s,rfl⟩
    refine ⟨fun l => ∑ j, s j * (b.repr (t j).val l : ℂ),?_⟩
    apply PiLp.ext
    intro i
    change ∑ l, (∑ j, s j * (b.repr (t j).val l : ℂ)) * ((b l).val (e i) : ℂ) =
      ∑ j, s j * ((t j).val.val (e i) : ℂ)
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum,col]
  apply Submodule.eq_of_le_of_finrank_le inc
  rw [LinearMap.finrank_range_of_inj inj]
  exact LinearMap.finrank_range_le B

theorem u27_sublattice_distance (x : Idx → ℂ) {ε : ℝ}
    (hd : Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℂ Idx)
      (complexSpace W : Set _) ≤ ε) :
    let a := fun j i => (t j).val.val (e i)
    let y := fun i => x (e i)
    (appAEuclideanMapN6 a).range =
      (appAEuclideanMapN6 (fun j i => (b j).val (e i))).range ∧
    Metric.infDist (WithLp.toLp 2 y : EuclideanSpace ℂ (Option κ))
      ((appAEuclideanMapN6 a).range : Set _) ≤ ε ∧
    Metric.infDist y ((appACoordinatesN6 a).range : Set _) ≤ ε ∧
    ∃ s : Fin n → ℂ, ‖WithLp.toLp 2 y - appAEuclideanMapN6 a s‖ ≤ ε ∧
      ∀ i, ‖x (e i) - ∑ j, s j * ((t j).val.val (e i) : ℂ)‖ ≤ ε := by
  intro a y
  have eq := u27_sublattice_range W b T t e
  have sub : Metric.infDist (WithLp.toLp 2 y : EuclideanSpace ℂ (Option κ))
      ((appAEuclideanMapN6 a).range : Set _) ≤ ε := by
    unfold a
    rw [eq]
    exact appAComplexDistanceN6 e W b x hd
  exact ⟨eq,sub,appAEuclideanN6 a y sub⟩

#print axioms u27_sublattice_range
#print axioms u27_sublattice_distance
end Q484.Tensor
