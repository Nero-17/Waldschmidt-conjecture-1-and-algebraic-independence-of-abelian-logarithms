import Q484.Upper.Tower
import Q484.JointCrystal.ManyNodeUnramified
import Q484.JointCrystal.ManyNodeSimultaneous

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper
open scoped Classical
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  {h : ℕ} (e : Words σ h) (pool : Finset ℕ) [inst : ∀ p : ↥pool, Fact p.val.Prime]
  (eqns : Set (Words σ h → ℤ))
  (comp : ∀ p : ↥pool, Submodule (ZMod p.val) (Words σ h → ZMod p.val))
  (hc : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val eqns) (comp p))
  (r y : ℕ) (threshold : ℝ) (N q : ℕ)

open Q484.Division
section
variable [IsGalois K L] [NeZero N]
include d in
private theorem exactLayer (D : IntermediateField K L) [FiniteDimensional K D] [Normal K D] :
    ∃ M : IntermediateField K L, FiniteDimensional K M ∧
      ∃ _ : Normal K M, M = D ⊔ IntermediateField.fixedField (manyNodeLetterAct d N (NeZero.ne N)).ker ∧ D ≤ M ∧
        Module.finrank K M ≤ Module.finrank K D * N ^ (4 * (Fintype.card σ + 1)) ∧
        ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
          ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
            g • x.val = x.val := by
  classical
  let A := IntermediateField.fixedField (manyNodeLetterAct d N (NeZero.ne N)).ker
  have hb := manyNodeTorsionField d N
  letI : FiniteDimensional K A := hb.1
  letI : Normal K A := hb.2.1
  let M := D ⊔ A
  refine ⟨M,IntermediateField.finiteDimensional_sup D A,?_,rfl,le_sup_left,
    (IntermediateField.finrank_sup_le D A).trans (Nat.mul_le_mul_left _ hb.2.2.2),?_⟩
  · dsimp only [M]
    infer_instance
  · intro g hg i x
    have ha : g ∈ A.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      let w : M := ⟨z,(show A ≤ M from le_sup_right) hz⟩
      have hw := g.restrictNormal_commutes M w
      rw [hg] at hw
      exact hw.symm
    have he : manyNodeLetterAct d N (NeZero.ne N) g = 1 :=
      MonoidHom.mem_ker.mp (show g ∈ (manyNodeLetterAct d N (NeZero.ne N)).ker from
        hb.2.2.1 ▸ ha)
    let y : ManyNodePoints E L N := Function.update (fun _ _ => 0) i (fun _ => x)
    obtain ⟨v,hv⟩ := (manyNodeDecode d N).surjective y
    have ht := manyNodeDecode_act d N g v i 0
    rw [he,show (1 : CoordinateAut (Q484.CrystalFull.Letter σ) N) v = v from rfl,hv] at ht
    simp only [y,Function.update_self] at ht
    exact congrArg Subtype.val ht.symm


end
theorem manyNodePriced [IsGalois K L] [NeZero N]
    (D : IntermediateField K L) [FiniteDimensional K D] [Normal K D]
    [NumberField D] (S : Finset ℕ) (b : ℕ) (hd : Module.finrank K D ≤ N ^ b)
    (base : unramifiedOutside K D (S ∪ N.primeFactors))
    (good : ∀ i, ∀ T : IntermediateField K L, ∀ [NumberField T],
      T = IntermediateField.fixedField (markedStabilizer K L N
          (0 : WeierstrassCurve.Affine.Point ((E i).baseChange L))) →
      unramifiedOutside K T (S ∪ N.primeFactors))
    (hq : q ∣ N) (hdv : ∀ p : ↥pool, p.val ∣ N) :
    ∃ (M : IntermediateField K L) (_ : FiniteDimensional K M) (_ : IsGalois K M)
      (_ : NumberField M) (_ : IsScalarTower ℚ K M) (_ : Fintype (M ≃ₐ[K] M)),
      D ≤ M ∧ Module.finrank K M ≤ N ^ (b + 4 * (Fintype.card σ + 1)) ∧ unramifiedOutside K M (S ∪ N.primeFactors) ∧ ∃ act : (M ≃ₐ[K] M) →* CoordinateAut (Words σ h) N,
      (∀ g : L ≃ₐ[K] L, act (g.restrictNormal M) = manyNodeFiniteAct d h N (NeZero.ne _) g) ∧
      (∀ (g : L ≃ₐ[K] L) p, reduceRepresentation (hdv p) act (g.restrictNormal M) =
        poolGalois d h pool g p) ∧
      (∀ z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns,
        let S := samplingSubgroup e pool hq hdv (fun p => pulledGraph (hc p) (z p))
        (Finset.univ.image (fun g : M ≃ₐ[K] M =>
          S.map (act g).toAddEquiv.toAddMonoidHom)).card ≤ N ^ (4 * (Fintype.card σ + 1))) ∧
      ((∀ z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns,
        Nonempty (NodeOrbitData e pool hq hdv eqns comp hc act r y z threshold)) →
        Nonempty (ManyNodeStage d e pool eqns comp hc r y threshold N q)) := by
  obtain ⟨M,fd,gal,eq,le,deg,fixed⟩ := exactLayer d N D
  letI : IsGalois K M := towerGalois K M
  letI : NumberField M := towerNumberField K M
  letI : Fintype (M ≃ₐ[K] M) := Fintype.ofFinite _
  refine ⟨M,fd,inferInstance,inferInstance,inferInstance,inferInstance,le,by rw [pow_add]; exact deg.trans (Nat.mul_le_mul_right _ hd),manyNodeUnramified d N D S base good M eq,
    manyNodeLayerAct d N M fixed h,manyNodeLayerAct_spec d N M fixed,?_,?_,?_⟩
  · intro g p
    exact manyNodeFiniteAct_agree d h N (NeZero.ne _) M _
      (manyNodeLayerAct_spec d N M fixed) ⟨p.val,(inst p).out⟩ (hdv p) g
  · intro z S
    exact manyNodeSubgroupOrbit d h N M fixed S
  · exact manyNodeLayer_stage d e pool eqns comp hc r y threshold N q M fixed hq hdv

end
end Q484.JointCrystal


