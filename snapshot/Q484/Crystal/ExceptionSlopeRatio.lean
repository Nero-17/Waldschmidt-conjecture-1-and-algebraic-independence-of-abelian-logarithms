import Q484.JointCrystal.ManyNodeKernel
import Q484.Crystal.ExceptionScalar

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal

variable {σ k K : Type} [Field k] [Field K] [Algebra k K]

/-- Any common nonzero CM rescaling cancels from the ratio of the two
first-column slopes. The four entries belong to the standard chart. -/
theorem exceptionSlopeRatio (B : σ → Frame K)
    (hi : AlgebraicIndependent k (chart (fun _ => true) B))
    {i j : σ} (hij : i ≠ j) {x : K} (hx : x ≠ 0) :
    Transcendental k ((x * B i 1 0 / B i 0 0) / (x * B j 1 0 / B j 0 0)) := by
  let f := chart (fun _ => true) B
  let s : Set (σ × Fin 3) := {t | t ≠ (i,2)}
  let F := IntermediateField.adjoin k (f '' s)
  have mem (t : σ × Fin 3) (ht : t ≠ (i,2)) : f t ∈ F :=
    IntermediateField.subset_adjoin k _ ⟨t,ht,rfl⟩
  have nz (t : σ × Fin 3) : f t ≠ 0 := by
    intro h
    apply hi.transcendental t
    change IsAlgebraic k (f t)
    rw [h]
    exact isAlgebraic_zero
  have ai : B i 0 0 ≠ 0 := nz (i,0)
  have aj : B j 0 0 ≠ 0 := nz (j,0)
  have cj : B j 1 0 ≠ 0 := nz (j,2)
  have mc : B i 0 0 * B j 1 0 / B j 0 0 ∈ F :=
    F.div_mem (F.mul_mem (mem (i,0) (by simp)) (mem (j,2) (by simp [Ne.symm hij])))
      (mem (j,0) (by simp))
  have hc : IsAlgebraic F (B i 0 0 * B j 1 0 / B j 0 0) :=
    isAlgebraic_algebraMap (⟨_,mc⟩ : F)
  have ht : Transcendental F (B i 1 0) := by
    intro h
    exact hi.transcendental_adjoin (s := s) (i := (i,2)) (by simp [s])
      (IntermediateField.isAlgebraic_adjoin_iff.mp h)
  intro h
  apply ht
  have alg := (h.extendScalars (algebraMap k F).injective).mul hc
  have eq : (x * B i 1 0 / B i 0 0) / (x * B j 1 0 / B j 0 0) *
      (B i 0 0 * B j 1 0 / B j 0 0) = B i 1 0 := by field_simp
  rwa [eq] at alg

theorem exceptionSlopeUnique (B : σ → Frame K)
    (hi : AlgebraicIndependent k (chart (fun _ => true) B))
    {x : K} (hx : x ≠ 0) :
    Set.Subsingleton {i | IsAlgebraic k (x * B i 1 0 / B i 0 0)} := by
  intro i hi' j hj'
  by_contra h
  apply exceptionSlopeRatio B hi h hx
  exact mem_algebraicClosure_iff.mp ((algebraicClosure k K).div_mem
    (mem_algebraicClosure_iff.mpr hi') (mem_algebraicClosure_iff.mpr hj'))

#print axioms exceptionSlopeRatio
#print axioms exceptionSlopeUnique

theorem exceptionSlopeHodge (B P : σ → Frame K)
    (hi : AlgebraicIndependent k (chart (fun _ => true) B))
    {x : K} (hx : x ≠ 0)
    (h₀ : ∀ i, P i 0 0 = B i 0 0) (h₁ : ∀ i, P i 1 0 = x * B i 1 0) :
    Set.Subsingleton {i | cmHodgeLine k (P i)} := by
  have aux (i : σ) (h : cmHodgeLine k (P i)) :
      IsAlgebraic k (x * B i 1 0 / B i 0 0) := by
    have hn : B i 0 0 ≠ 0 := by
      intro hz
      apply hi.transcendental (i,0)
      change IsAlgebraic k (B i 0 0)
      rw [hz]
      exact isAlgebraic_zero
    obtain ⟨c,hc⟩ := (exceptionHodgeScalar k (P i) (B i) x hn hx (h₀ i) (h₁ i)).mp h
    rw [← hc]
    exact isAlgebraic_algebraMap _
  intro i hi' j hj'
  exact exceptionSlopeUnique B hi hx (aux i hi') (aux j hj')

#print axioms exceptionSlopeHodge
end Q484.Crystal
