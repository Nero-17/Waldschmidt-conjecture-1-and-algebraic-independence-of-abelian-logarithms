import Q484.HeightFull.RankFineTensorJoint
import Q484.HeightFull.Regulator
import Q484.HeightFull.Completion
namespace Q484.Height
open scoped TensorProduct
open Filter Topology
variable (p : ℕ) [Fact p.Prime] {I X G : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup X] [AddCommGroup G] [Finite ↥(Submodule.torsion ℤ G)]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [TotallySeparatedSpace X]

theorem fineTensorIntegralRegulator [Nonempty I] {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [Algebra ℚ_[p] L]
    (basis : Module.Basis (Option I) ℤ (G ⧸ Submodule.torsion ℤ G)) (P : Option I → G)
    (hp : ∀ i, (Submodule.torsion ℤ G).mkQ (P i) = basis i)
    (actualPoint : G →+ X) (inj : Function.Injective actualPoint)
    (e : ℚ_[p] → X) (localLog : X →+ ℚ_[p]) (hc : Continuous localLog)
    (he : Filter.map e (𝓝 0) = 𝓝 0) (hl : ∀ᶠ u in 𝓝 0, localLog (e u) = u)
    (q : G →+ ℚ_[p]) (hq : q = localLog.comp actualPoint)
    (B : LinearMap.BilinForm L (Option I → L)) (h : Sym2 (Option I) → L)
    (entries : ∀ i k, B (Pi.single i 1) (Pi.single k 1) = h s(i,k))
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap ℚ_[p] L (q (P i))) h)) :
    ∃ d : (ℤ_[p] ⊗[ℤ] G) ≃ₗ[ℤ_[p]] (Option I → ℤ_[p]) × (ℤ_[p] ⊗[ℤ] ↥(Submodule.torsion ℤ G)),
      (∀ i, d (1 ⊗ₜ[ℤ] P i) = (Pi.single i 1,0)) ∧
      (∀ t : Submodule.torsion ℤ G, d (1 ⊗ₜ[ℤ] t.val) = (0,1 ⊗ₜ[ℤ] t)) ∧
      let φ := rankFineNatural p ((rankFineLimitMap p X).comp actualPoint)
      let lift := fun z : LinearMap.ker φ => fun i =>
        algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] ((d z.val).1 i))
      ∃ b : Module.Basis I ℤ_[p] (LinearMap.ker φ),
        Transcendental (IntermediateField.adjoin K (Set.range fun i => algebraMap ℚ_[p] L (q (P i))))
          (Matrix.of fun i k => B (lift (b i)) (lift (b k))).det := by
  obtain ⟨d,j,primary,hj,ef,et,eq⟩ := rankFineTensorSplit p basis P hp actualPoint inj
  letI := rankFinePrimaryFinite p ↥(Submodule.torsion ℤ G)
  obtain ⟨H,_,hH,chart⟩ := rankFineOpen e localLog he hl
  let log := rankFineLimitLinear p X localLog hc
  obtain ⟨index,injective,injT⟩ := local_completion_chart H hH.index_ne_zero localLog chart j hj primary
    (rankFineLimitMap p X) (rankFineLimitContinuous p X) (rankFineLimitSurjective p X).denseRange
    (rankFineLimitProj p X) log.toAddMonoidHom (rankFineLimitLinear_apply p X localLog hc)
  let ψ := rankFineLocal p P actualPoint j primary
  have ht : Function.Injective (fun t => ψ (0,t)) := by
    intro t s hts
    apply injT
    simpa only [ψ,rankFineLocal_torsion] using hts
  have coord : (fun i => algebraMap ℚ_[p] L (log (ψ (Pi.single i 1,0)))) =
      (fun i => algebraMap ℚ_[p] L (q (P i))) := by
    funext i
    rw [show ψ (Pi.single i 1,0) = _ from rankFineLocal_free p P actualPoint j primary i,
      hq, AddMonoidHom.comp_apply]
    exact congrArg (algebraMap ℚ_[p] L) (rankFineLimitLinear_apply p X localLog hc _)
  obtain ⟨b,hb⟩ := regulator_from_local_chart ψ log (H.map (rankFineLimitMap p X)) index
    injective ht B h entries (K := K) (by rw [coord]; exact hi)
  rw [coord] at hb
  refine ⟨d,ef,et,?_⟩
  intro φ lift
  have heq (z) : ψ (d z) = φ z := DFunLike.congr_fun eq z
  let E : LinearMap.ker φ ≃ₗ[ℤ_[p]] LinearMap.ker ψ :=
    { toFun := fun z => ⟨d z.val, (heq z.val).trans z.property⟩
      invFun := fun z => ⟨d.symm z.val, by
        rw [LinearMap.mem_ker, ← heq, d.apply_symm_apply]; exact z.property⟩
      left_inv := fun z => Subtype.ext (d.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (d.apply_symm_apply z.val)
      map_add' := fun x y => Subtype.ext (map_add d x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smul d a x.val) }
  refine ⟨b.map E.symm, ?_⟩
  have hlift (i : I) : lift ((b.map E.symm) i) =
      fun k => algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] ((b i).val.1 k)) := by
    rw [Module.Basis.map_apply]
    funext k
    change algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] ((d (d.symm (b i).val)).1 k)) = _
    rw [d.apply_symm_apply]
  simp_rw [hlift]
  exact hb

#print axioms fineTensorIntegralRegulator
end Q484.Height
