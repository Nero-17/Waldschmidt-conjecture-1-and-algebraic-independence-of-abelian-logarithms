import JU27Distance
import Q484.Unnumbered.AppAEuclideanN6

namespace Q484.U27Actual
open Q484.Tensor

variable {κ : Type} [Fintype κ] {r : ℕ}

theorem euclideanMapRange (a : Fin r → Option κ → ℤ) :
    (appAEuclideanMapN6 a).range = Submodule.span ℂ
      (Set.range (fun j => (WithLp.toLp 2 (fun i => (a j i : ℂ)) :
        EuclideanSpace ℂ (Option κ)))) := by
  classical
  have h (j : Fin r) : appAEuclideanMapN6 a (Pi.single j 1) =
      WithLp.toLp 2 (fun i => (a j i : ℂ)) := by
    ext i
    change (∑ k, (Pi.single j (1 : ℂ) : Fin r → ℂ) k * (a k i : ℂ)) = (a j i : ℂ)
    simp [Pi.single_apply]
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    have hs : (∑ j, s j • (Pi.single j (1 : ℂ) : Fin r → ℂ)) = s := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hs, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul, h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, h j⟩

theorem sublatticeEuclideanDistance {L : Type*} [AddCommGroup L]
    (T : AddSubgroup L) [T.FiniteIndex] (v : Module.Basis (Fin r) ℤ T)
    (a : L →+ (Option κ → ℤ)) (x : Option κ → ℂ) (m : ℕ)
    (hd : Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℂ (Option κ))
      (Submodule.span ℂ (Set.range (fun y : L =>
        (WithLp.toLp 2 (fun i => (a y i : ℂ)) : EuclideanSpace ℂ (Option κ)))) :
          Set _) ≤ 1 / 2^m) :
    Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℂ (Option κ))
      ((appAEuclideanMapN6 (fun j => a (v j).val)).range : Set _) ≤ 1 / 2^m := by
  let f : L →+ EuclideanSpace ℂ (Option κ) :=
    { toFun := fun y => WithLp.toLp 2 (fun i => (a y i : ℂ))
      map_zero' := by ext i; simp
      map_add' := by intro y z; ext i; simp }
  rw [euclideanMapRange]
  exact finiteIndexDistance T v f (WithLp.toLp 2 x) m hd

end Q484.U27Actual
