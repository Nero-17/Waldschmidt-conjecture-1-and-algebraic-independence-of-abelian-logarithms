import JU27Range

namespace Q484.U27Actual
open Q484.Tensor
variable {κ : Type} [Fintype κ] {r : ℕ}
theorem sublatticeEuclideanWitness {L : Type*} [AddCommGroup L]
    (T : AddSubgroup L) [T.FiniteIndex] (v : Module.Basis (Fin r) ℤ T)
    (a : L →+ (Option κ → ℤ)) (x : Option κ → ℂ) (m : ℕ)
    (hd : Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℂ (Option κ))
      (Submodule.span ℂ (Set.range (fun y : L =>
        (WithLp.toLp 2 (fun i => (a y i : ℂ)) : EuclideanSpace ℂ (Option κ)))) :
          Set _) ≤ 1 / 2^m) :
    ∃ s : Fin r → ℂ, dist (WithLp.toLp 2 x : EuclideanSpace ℂ (Option κ))
      (appAEuclideanMapN6 (fun j => a (v j).val) s) ≤ 1 / 2^m := by
  let P := (appAEuclideanMapN6 (fun j => a (v j).val)).range
  have h := sublatticeEuclideanDistance T v a x m hd
  obtain ⟨y, hy, he⟩ := P.closed_of_finiteDimensional.exists_infDist_eq_dist
    (show (P : Set (EuclideanSpace ℂ (Option κ))).Nonempty from ⟨0, P.zero_mem⟩)
    (WithLp.toLp 2 x)
  obtain ⟨s, rfl⟩ := (show ∃ s, appAEuclideanMapN6 (fun j => a (v j).val) s = y from hy)
  exact ⟨s, he.symm.le.trans h⟩

end Q484.U27Actual
