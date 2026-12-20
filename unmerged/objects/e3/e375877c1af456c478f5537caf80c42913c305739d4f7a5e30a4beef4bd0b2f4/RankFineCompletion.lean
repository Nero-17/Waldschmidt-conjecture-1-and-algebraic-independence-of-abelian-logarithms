import Q484.HeightFull.RankFineMap
import Q484.HeightFull.RankFineKernel
import Q484.HeightFull.Completion
import Q484.HeightFull.Regulator

namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {I X T Y : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup T] [Module ℤ_[p] T] [Finite T]
  [AddCommGroup Y] [Module ℤ_[p] Y] [TopologicalSpace Y] [T2Space Y]

theorem rankFineCompletion
    (φ : ((Option I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y)
    (H : AddSubgroup X) (finite : H.index ≠ 0)
    (localLog : X →+ ℚ_[p]) (chart : Set.InjOn localLog H)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (ι : X →+ Y) (cont : Continuous ι) (dense : DenseRange ι)
    (projection : ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (comm : ∀ x, log (ι x) = localLog x)
    (torsion : ∀ t, φ (0,t) = ι (j t)) :
    let f : (Option I → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] :=
      ∑ i, log (φ (Pi.single i 1,0)) • LinearMap.proj i
    let J := rankFineMap p (Option I) T
    Submodule.span ℚ_[p] (Set.range fun z : LinearMap.ker φ => J z.val) = LinearMap.ker f ∧
    ∀ (B : LinearMap.BilinForm ℚ_[p] (Option I → ℚ_[p])), (B.restrict (LinearMap.ker f)).Nondegenerate →
      ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B (J x.val) (J y.val) = 0) → x = 0 := by
  intro f J
  obtain ⟨index,injective,injT⟩ :=
    local_completion_chart H finite localLog chart j hj primary ι cont dense projection
      log.toAddMonoidHom comm
  obtain ⟨a,ha⟩ := local_log_kernel_bound log (H.map ι) index injective
  refine rankFineKernel J φ log f ?_ ?_ (rankFineMap_clear p (Option I) T) ?_
  · rintro ⟨x,t⟩
    simpa only [f, J, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, rankFineMap_apply] using (global_log_coordinates φ log x t).symm
  · rintro ⟨x,t⟩ hφ hx
    have hz : x = 0 := (rankFineMap_zero_iff p (Option I) T (x,t)).mp hx
    subst x
    have ht : t = 0 := injT (by simpa only [torsion, map_zero] using hφ)
    subst t
    rfl
  · intro y hy
    exact ⟨(p : ℤ_[p])^a, pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), ha y hy⟩

#print axioms rankFineCompletion
end Q484.Height
