import Q484.JointCrystal.ManyNodeOrdered
import Q484.JointCrystal.ManyRealCostPriced
import Q484.JointCrystal.ManyRealCostAll
import Q484.JointCrystal.ManyNodePriced

namespace Q484.JointCrystal
open Q484.General Q484.Upper Q484.CrystalFull Q484.Readout Q484.Stopping Q484.Height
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
theorem many_real_cost_ordered (ell : ∀ i, (E i).IsElliptic)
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
      ∃ ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter σ) N,
      (∀ g : L ≃ₐ[K] L, ρ (g.restrictNormal M) = manyNodeLetterAct d N (NeZero.ne _) g) ∧
      (∀ (g : L ≃ₐ[K] L) x i j, manyNodeDecode d N (ρ (g.restrictNormal M) x) i j =
        torsionTranslate N g (manyNodeDecode d N x i j)) ∧
      ∀ h : ℕ, let act := (orderedTensor (ZMod N) (Q484.CrystalFull.Letter σ) (2*h)).comp ρ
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
  obtain ⟨S,sub,pr,build⟩ := many_real_cost_priced d ell S₀ hs
  refine ⟨S,sub,pr,?_⟩
  intro N _ D _ _ _ b hd base
  obtain ⟨M,fd,gal,nf,tower,fin,le,deg,unram,price,fixed,models⟩ := build N D b hd base
  obtain ⟨ρ,hρ⟩ := manyNodeLetter_descend d N M fixed
  refine ⟨M,fd,gal,nf,tower,fin,le,deg,unram,price,fixed,ρ,hρ,?_,?_⟩
  · intro g x i j
    rw [hρ,manyNodeDecode_act]
  intro h
  have he : manyNodeLayerAct d N M fixed h = (orderedTensor (ZMod N) (Q484.CrystalFull.Letter σ) (2*h)).comp ρ := by
    apply MonoidHom.ext
    intro t
    obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective L t
    have ht : g.restrictNormal M = t := hg
    rw [← ht]
    rw [MonoidHom.comp_apply,hρ,manyNodeLayerAct_spec,manyNodeFiniteAct_ordered]
  rw [← he]
  exact models h

#print axioms many_real_cost_ordered
end Q484.JointCrystal
