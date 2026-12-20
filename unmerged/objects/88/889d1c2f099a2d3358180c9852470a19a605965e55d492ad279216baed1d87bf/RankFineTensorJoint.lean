import Q484.HeightFull.RankFineTensorSplit

namespace Q484.Height
open scoped TensorProduct
open Filter Topology
variable (p : ℕ) [Fact p.Prime] {I X G : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup X] [AddCommGroup G] [Finite ↥(Submodule.torsion ℤ G)]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [TotallySeparatedSpace X]

theorem rankFineTensorJoint {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra ℚ_[p] L]
    (basis : Module.Basis (Option I) ℤ (G ⧸ Submodule.torsion ℤ G)) (P : Option I → G)
    (hp : ∀ i, (Submodule.torsion ℤ G).mkQ (P i) = basis i)
    (actualPoint : G →+ X) (inj : Function.Injective actualPoint)
    (e : ℚ_[p] → X) (localLog : X →+ ℚ_[p]) (hc : Continuous localLog)
    (he : Filter.map e (𝓝 0) = 𝓝 0) (hl : ∀ᶠ u in 𝓝 0, localLog (e u) = u)
    (q : G →+ ℚ_[p]) (hq : q = localLog.comp actualPoint)
    (B : LinearMap.BilinForm ℚ_[p] (Option I → ℚ_[p])) (h : Sym2 (Option I) → ℚ_[p])
    (entries : ∀ i k, B (Pi.single i 1) (Pi.single k 1) = h s(i,k))
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap ℚ_[p] L (q (P i)))
      (fun z => algebraMap ℚ_[p] L (h z)))) :
    ∃ d : (ℤ_[p] ⊗[ℤ] G) ≃ₗ[ℤ_[p]] (Option I → ℤ_[p]) × (ℤ_[p] ⊗[ℤ] ↥(Submodule.torsion ℤ G)),
      (∀ i, d (1 ⊗ₜ[ℤ] P i) = (Pi.single i 1,0)) ∧
      (∀ t : Submodule.torsion ℤ G, d (1 ⊗ₜ[ℤ] t.val) = (0,1 ⊗ₜ[ℤ] t)) ∧
      let φ := rankFineNatural p ((rankFineLimitMap p X).comp actualPoint)
      let J := rankFineMap p (Option I) (ℤ_[p] ⊗[ℤ] ↥(Submodule.torsion ℤ G))
      ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B (J (d x.val)) (J (d y.val)) = 0) → x = 0 := by
  obtain ⟨d,j,primary,hj,ef,et,eq⟩ := rankFineTensorSplit p basis P hp actualPoint inj
  letI := rankFinePrimaryFinite p ↥(Submodule.torsion ℤ G)
  have hnd := rankFineLocalJoint p P actualPoint e localLog hc he hl j hj primary q hq B h entries hi
  refine ⟨d,ef,et,?_⟩
  intro φ J x hx
  have hφ (z) : rankFineLocal p P actualPoint j primary (d z) = φ z := DFunLike.congr_fun eq z
  have hm : d x.val ∈ LinearMap.ker (rankFineLocal p P actualPoint j primary) :=
    (hφ _).trans x.property
  have hz : (⟨d x.val, hm⟩ : LinearMap.ker (rankFineLocal p P actualPoint j primary)) = 0 := by
    apply hnd
    intro y
    have hy : d.symm y.val ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, ← hφ, d.apply_symm_apply]
      exact y.property
    simpa only [d.apply_symm_apply] using hx ⟨_,hy⟩
  apply Subtype.ext
  apply d.injective
  change d x.val = d 0
  rw [map_zero]
  exact congrArg Subtype.val hz

#print axioms rankFineTensorJoint
end Q484.Height
