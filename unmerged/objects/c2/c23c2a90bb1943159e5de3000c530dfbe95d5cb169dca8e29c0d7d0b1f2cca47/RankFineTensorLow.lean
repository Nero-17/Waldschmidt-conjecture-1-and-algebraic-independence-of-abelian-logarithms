import Q484.HeightFull.RankFineTensorSplit
import Q484.HeightFull.RankFineLocalLow

namespace Q484.Height
open scoped TensorProduct
open Filter Topology

theorem rankFineTensorLow (p : ℕ) [Fact p.Prime] {I X G : Type} [Fintype I] [DecidableEq I]
    [Subsingleton I] [AddCommGroup X] [AddCommGroup G] [Finite ↥(Submodule.torsion ℤ G)]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [TotallySeparatedSpace X]
    (basis : Module.Basis I ℤ (G ⧸ Submodule.torsion ℤ G)) (P : I → G)
    (hp : ∀ i, (Submodule.torsion ℤ G).mkQ (P i) = basis i)
    (actualPoint : G →+ X) (inj : Function.Injective actualPoint)
    (e : ℚ_[p] → X) (localLog : X →+ ℚ_[p]) (hc : Continuous localLog)
    (he : Filter.map e (𝓝 0) = 𝓝 0) (hl : ∀ᶠ u in 𝓝 0, localLog (e u) = u) :
    let φ := rankFineNatural p ((rankFineLimitMap p X).comp actualPoint)
    LinearMap.ker φ = ⊥ ∧ ∀ (B : LinearMap.ker φ → LinearMap.ker φ → ℚ_[p])
      (v : Empty → LinearMap.ker φ), (Matrix.of fun i k => B (v i) (v k)).det = 1 := by
  intro φ
  obtain ⟨d,j,primary,hj,_,_,eq⟩ := rankFineTensorSplit p basis P hp actualPoint inj
  letI := rankFinePrimaryFinite p ↥(Submodule.torsion ℤ G)
  have free : LinearIndependent ℤ P := by
    apply LinearIndependent.of_comp (Submodule.torsion ℤ G).mkQ
    rw [show (Submodule.torsion ℤ G).mkQ ∘ P = basis from funext hp]
    exact basis.linearIndependent
  have hk := (rankFineLocalLow p P actualPoint e localLog hc he hl j hj primary inj free).1
  refine ⟨eq_bot_iff.mpr ?_, by intros; simp⟩
  intro x hx
  have hm : d x ∈ LinearMap.ker (rankFineLocal p P actualPoint j primary) :=
    (show rankFineLocal p P actualPoint j primary (d x) = φ x from DFunLike.congr_fun eq x).trans hx
  rw [hk,Submodule.mem_bot] at hm
  exact d.injective (hm.trans (map_zero d).symm)

#print axioms rankFineTensorLow
end Q484.Height
