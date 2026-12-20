import Q484.HeightFull.RankFineTensorJoint
import Q484.HeightFull.RankFineTensorHeight
import Q484.HeightFull.RankFineEntries

namespace Q484.Height
open scoped TensorProduct
open Filter Topology
variable (p : ℕ) [Fact p.Prime] {I X G : Type} [Fintype I] [DecidableEq I] [LinearOrder (Option I)]
    [AddCommGroup X] [AddCommGroup G] [Finite ↥(Submodule.torsion ℤ G)]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [TotallySeparatedSpace X]

theorem rankFineTensorEntries {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra ℚ_[p] L]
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
    ∃ (B : LinearMap.BilinForm ℚ_[p] (Option I → ℚ_[p]))
      (d : (ℤ_[p] ⊗[ℤ] G) ≃ₗ[ℤ_[p]] (Option I → ℤ_[p]) × (ℤ_[p] ⊗[ℤ] ↥(Submodule.torsion ℤ G))),
      (∀ i k, B (Pi.single i 1) (Pi.single k 1) = heightPolar H (P i) (P k)) ∧
      (∀ i, d (1 ⊗ₜ[ℤ] P i) = (Pi.single i 1,0)) ∧
      (∀ t : Submodule.torsion ℤ G, d (1 ⊗ₜ[ℤ] t.val) = (0,1 ⊗ₜ[ℤ] t)) ∧
      let φ := rankFineNatural p ((rankFineLimitMap p X).comp actualPoint)
      let J := rankFineMap p (Option I) (ℤ_[p] ⊗[ℤ] ↥(Submodule.torsion ℤ G))
      (∀ x y : G, B (J (d (1 ⊗ₜ[ℤ] x))) (J (d (1 ⊗ₜ[ℤ] y))) = heightPolar H x y) ∧
      ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B (J (d x.val)) (J (d y.val)) = 0) → x = 0 := by
  obtain ⟨B,h,entries,hp',hj⟩ := rankFineEntriesEquiv P q hh hi (Equiv.refl (Option I))
  obtain ⟨d,ef,et,hnd⟩ := rankFineTensorJoint p basis P hp actualPoint inj e localLog hc he hl
    q hq B h entries hj
  have eq (i k) := (entries i k).trans (hp' i k)
  exact ⟨B,d,eq,ef,et,rankFineTensorHeight p basis P hp hh B eq d ef,hnd⟩

#print axioms rankFineTensorEntries
end Q484.Height


