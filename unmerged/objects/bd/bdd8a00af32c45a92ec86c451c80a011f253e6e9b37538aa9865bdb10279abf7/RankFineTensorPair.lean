import Q484.HeightFull.RankFineTensorEntries

namespace Q484.Height
open scoped TensorProduct
open Filter Topology
variable (p : ℕ) [Fact p.Prime] {I X G : Type} [Fintype I] [DecidableEq I] [LinearOrder (Option I)]
    [AddCommGroup X] [AddCommGroup G] [Finite ↥(Submodule.torsion ℤ G)]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [TotallySeparatedSpace X]

theorem rankFineTensorPair {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra ℚ_[p] L]
    (basis : Module.Basis (Option I) ℤ (G ⧸ Submodule.torsion ℤ G)) (P : Option I → G)
    (hp : ∀ i, (Submodule.torsion ℤ G).mkQ (P i) = basis i)
    (actualPoint : G →+ X) (inj : Function.Injective actualPoint)
    (e : ℚ_[p] → X) (localLog : X →+ ℚ_[p]) (hc : Continuous localLog)
    (he : Filter.map e (𝓝 0) = 𝓝 0) (hl : ∀ᶠ u in 𝓝 0, localLog (e u) = u)
    (q : G →+ ℚ_[p]) (hq : q = localLog.comp actualPoint)
    {b H : G → ℚ_[p]} (hh : BernardiNormalized b H)
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap ℚ_[p] L (q (P i)))
      (fun z : PairIndex (Option I) => algebraMap ℚ_[p] L
        (heightPolar H (P z.val.1) (P z.val.2))))) :
    ∃ Hₚ : (ℤ_[p] ⊗[ℤ] G) →ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] G) →ₗ[ℤ_[p]] ℚ_[p],
      (∀ x y : G, Hₚ (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar H x y) ∧
      let φ := rankFineNatural p ((rankFineLimitMap p X).comp actualPoint)
      ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, Hₚ x.val y.val = 0) → x = 0 := by
  obtain ⟨B,d,_,_,_,hxy,hnd⟩ :=
    rankFineTensorEntries p basis P hp actualPoint inj e localLog hc he hl q hq hh hi
  exact ⟨rankFineTensorForm p B d,hxy,hnd⟩

#print axioms rankFineTensorPair
end Q484.Height

