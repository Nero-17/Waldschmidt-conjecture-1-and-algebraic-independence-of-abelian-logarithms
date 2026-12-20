import Q484.JointCrystal.ManyNodeFieldStage

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  {h : ℕ} (e : Words σ h) (pool : Finset ℕ) [inst : ∀ p : ↥pool, Fact p.val.Prime]
  (eqns : Set (Words σ h → ℤ))
  (comp : ∀ p : ↥pool, Submodule (ZMod p.val) (Words σ h → ZMod p.val))
  (hc : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val eqns) (comp p))
  (r y : ℕ)
  (z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns)
  (threshold : ℝ)

variable [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [Normal K M] [Fintype (M ≃ₐ[K] M)] {N : ℕ} [NeZero N]
  (hdv : ∀ p : ↥pool, p.val ∣ N)
  (act : (M ≃ₐ[K] M) →* CoordinateAut (Words σ h) N)
  (ha : ∀ g : L ≃ₐ[K] L, act (g.restrictNormal M) = manyNodeFiniteAct d h N (NeZero.ne _) g)

include ha in
theorem manyNode_bad_ratio :
    letI := poolFintype d h pool
    let W := fun p : ↥pool => reducedEquationLattice p.val eqns
    ((Finset.univ.filter fun g => complementEvent W comp hc
        (fun p => reduceRepresentation (hdv p) act) r g z).card : ℝ) /
        (Finset.univ : Finset (M ≃ₐ[K] M)).card =
      ((Finset.univ.filter fun g => complementEvent W comp hc
        (poolAction d h pool) r g z).card : ℝ) /
        (Finset.univ : Finset (poolGalois d h pool).range).card := by
  letI := poolFintype d h pool
  intro _ W
  symm
  exact pool_ratio d h pool (fun p => reduceRepresentation (hdv p) act)
    (AlgEquiv.restrictNormalHom M) (AlgEquiv.restrictNormalHom_surjective L)
    (fun g p => manyNodeFiniteAct_agree d h N (NeZero.ne _) M act ha
      ⟨p.val,(inst p).out⟩ (hdv p) g) _ comp hc r z

include ha in
theorem manyNode_bad_lift (g : L ≃ₐ[K] L) :
    let W := fun p : ↥pool => reducedEquationLattice p.val eqns
    complementEvent W comp hc (fun p => reduceRepresentation (hdv p) act)
        r (g.restrictNormal M) z ↔
      complementEvent W comp hc (poolAction d h pool) r
        ⟨poolGalois d h pool g,g,rfl⟩ z := by
  have eq (p : ↥pool) : reduceRepresentation (hdv p) act (g.restrictNormal M) =
      poolAction d h pool p ⟨poolGalois d h pool g,g,rfl⟩ :=
    manyNodeFiniteAct_agree d h N (NeZero.ne _) M act ha ⟨p.val,(inst p).out⟩ (hdv p) g
  intro W
  unfold complementEvent
  simp_rw [eq]

end Q484.JointCrystal
