import Q484.JointCrystal.ManyRealCostAll
import Q484.JointCrystal.ManyNodePriced

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Main Q484.Stopping Q484.Upper
open Q484.Division Q484.Readout
open scoped Classical
attribute [local instance] primeFact weierstrassAction
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  [IsGalois K L]

/-- The field, the action on words and the orbit bound are chosen before the
sampling graphs. In the last implication the resulting stage has this very field. -/
theorem many_real_cost_priced (ell : ∀ i, (E i).IsElliptic)
    (S₀ : Finset ℕ) (hs : ∀ p ∈ S₀, Nat.Prime p) :
    ∃ S : Finset ℕ, S₀ ⊆ S ∧ (∀ p ∈ S, Nat.Prime p) ∧
    ∀ (N : ℕ) [NeZero N] (D : IntermediateField K L) [FiniteDimensional K D]
    [NumberField D] [IsGalois K D] (b : ℕ), Module.finrank K D ≤ N ^ b →
    unramifiedOutside K D (S₀ ∪ N.primeFactors) →
    ∃ (M : IntermediateField K L) (_ : FiniteDimensional K M) (_ : IsGalois K M)
      (_ : NumberField M) (_ : IsScalarTower ℚ K M) (_ : Fintype (M ≃ₐ[K] M)),
      D ≤ M ∧ Module.finrank K M ≤ N ^ (b + 4 * (Fintype.card σ + 1)) ∧
      unramifiedOutside K M (S ∪ N.primeFactors) ∧
      (Module.finrank ℚ M : ℝ) + rootDiscr M ≤
        divisionBoundConstant K S * (N : ℝ) ^ (b + 4 * (Fintype.card σ + 1) + 1) ∧
      ∃ fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
          ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
            g • x.val = x.val,
      ∀ h : ℕ, let act := manyNodeLayerAct d N M fixed h
      (∀ g : L ≃ₐ[K] L, act (g.restrictNormal M) = manyNodeFiniteAct d h N (NeZero.ne _) g) ∧
      (∀ H : AddSubgroup (Words σ h → ZMod N),
        (Finset.univ.image (fun g : M ≃ₐ[K] M =>
          H.map (act g).toAddEquiv.toAddMonoidHom)).card ≤ N ^ (4 * (Fintype.card σ + 1))) ∧
      ∀ (pool : Finset ℕ) [inst : ∀ p : ↥pool, Fact p.val.Prime]
        (hdv : ∀ p : ↥pool, p.val ∣ N),
      (∀ (g : L ≃ₐ[K] L) p, reduceRepresentation (hdv p) act (g.restrictNormal M) =
        poolGalois d h pool g p) ∧
      ∀ (e : Words σ h) (q : ℕ) (hq : q ∣ N) (eqns : Set (Words σ h → ℤ))
        (comp : ∀ p : ↥pool, Submodule (ZMod p.val) (Words σ h → ZMod p.val))
        (hc : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val eqns) (comp p)),
      (∀ z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns,
        let H := samplingSubgroup e pool hq hdv (fun p => pulledGraph (hc p) (z p))
        (Finset.univ.image (fun g : M ≃ₐ[K] M =>
          H.map (act g).toAddEquiv.toAddMonoidHom)).card ≤ N ^ (4 * (Fintype.card σ + 1))) ∧
      ∀ (r y : ℕ) (threshold : ℝ),
      (∀ z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns,
        Nonempty (NodeOrbitData e pool hq hdv eqns comp hc act r y z threshold)) →
        ∃ stage : ManyNodeStage d e pool eqns comp hc r y threshold N q, stage.M = ↥M := by
  obtain ⟨S,sub,pr,build⟩ := many_real_cost_all d ell S₀ hs
  refine ⟨S,sub,pr,?_⟩
  intro N _ D _ _ _ b hd base
  obtain ⟨M,fd,gal,nf,tower,le,deg,unram,price,fixed⟩ := build N D b hd base
  letI : Fintype (M ≃ₐ[K] M) := Fintype.ofFinite _
  refine ⟨M,fd,gal,nf,tower,inferInstance,le,deg,unram,price,fixed,?_⟩
  intro h act
  refine ⟨manyNodeLayerAct_spec d N M fixed,manyNodeSubgroupOrbit d h N M fixed,?_⟩
  intro pool inst hdv
  have compat (g : L ≃ₐ[K] L) (p : ↥pool) :
      reduceRepresentation (hdv p) act (g.restrictNormal M) = poolGalois d h pool g p :=
    manyNodeFiniteAct_agree d h N (NeZero.ne _) M _
      (manyNodeLayerAct_spec d N M fixed) ⟨p.val,(inst p).out⟩ (hdv p) g
  refine ⟨compat,?_⟩
  intro e q hq eqns comp hc
  refine ⟨fun z => manyNodeSubgroupOrbit d h N M fixed _,?_⟩
  intro r y threshold cert
  exact ⟨{ M := M, hq := hq, hdv := hdv, models := fun z => ⟨act,compat,cert z⟩ },rfl⟩

#print axioms many_real_cost_priced
end Q484.JointCrystal
