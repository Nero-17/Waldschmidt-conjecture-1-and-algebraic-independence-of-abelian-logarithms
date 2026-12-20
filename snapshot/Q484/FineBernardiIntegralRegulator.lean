import Q484.FineTensorIntegralRegulator
import Q484.HeightFull.RankFineTensorEntries
namespace Q484.Height
open scoped TensorProduct
open Filter Topology
variable (p : ℕ) [Fact p.Prime] {I X G : Type} [Fintype I] [DecidableEq I] [LinearOrder (Option I)]
    [AddCommGroup X] [AddCommGroup G] [Finite ↥(Submodule.torsion ℤ G)]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [TotallySeparatedSpace X]

theorem fineBernardiIntegralRegulator [Nonempty I] {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [Algebra ℚ_[p] L]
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
    ∃ A : (ℤ_[p] ⊗[ℤ] G) →ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] G) →ₗ[ℤ_[p]] ℚ_[p],
      (∀ x y : G, A (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar H x y) ∧
      let φ := rankFineNatural p ((rankFineLimitMap p X).comp actualPoint)
      ∃ c : Module.Basis I ℤ_[p] (LinearMap.ker φ),
        Transcendental (IntermediateField.adjoin K (Set.range fun i => algebraMap ℚ_[p] L (q (P i))))
          (Matrix.of fun i j => algebraMap ℚ_[p] L (A (c i).val (c j).val)).det := by
  obtain ⟨B,h,entries,polar,hj⟩ := rankFineEntriesEquiv P q hh hi (Equiv.refl (Option I))
  let D := (Pi.basisFun L (Option I)).constr L fun i =>
    (Pi.basisFun L (Option I)).constr L fun k => algebraMap ℚ_[p] L (h s(i,k))
  have hd (i k : Option I) : D (Pi.single i 1) (Pi.single k 1) = algebraMap ℚ_[p] L (h s(i,k)) := by
    rw [← Pi.basisFun_apply, ← Pi.basisFun_apply]
    simp only [D, Module.Basis.constr_basis]
  obtain ⟨d,ef,et,c,hc'⟩ := fineTensorIntegralRegulator p basis P hp actualPoint inj e localLog
    hc he hl q hq D (fun z => algebraMap ℚ_[p] L (h z)) hd hj
  have extB (x y : Option I → ℚ_[p]) :
      D (fun i => algebraMap ℚ_[p] L (x i)) (fun i => algebraMap ℚ_[p] L (y i)) =
        algebraMap ℚ_[p] L (B x y) := by
    have expand {F : Type} [Field F] (v : Option I → F) :
        v = ∑ i, v i • (Pi.single i 1 : Option I → F) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [expand (fun i => algebraMap ℚ_[p] L (x i)), expand (fun i => algebraMap ℚ_[p] L (y i))]

    conv_rhs => rw [expand x, expand y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      map_mul, entries, hd]
  refine ⟨rankFineTensorForm p B d, rankFineTensorHeight p basis P hp hh B
    (fun i k => (entries i k).trans (polar i k)) d ef, ?_⟩
  intro φ
  refine ⟨c, ?_⟩
  let J := rankFineMap p (Option I) (ℤ_[p] ⊗[ℤ] ↥(Submodule.torsion ℤ G))
  change Transcendental _ (Matrix.of fun i j =>
    algebraMap ℚ_[p] L (B (J (d (c i).val)) (J (d (c j).val)))).det
  simp_rw [← extB]
  exact hc'

#print axioms fineBernardiIntegralRegulator
end Q484.Height

