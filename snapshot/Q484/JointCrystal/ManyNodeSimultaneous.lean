import Q484.JointCrystal.ManyNodeLayer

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

variable [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [IsGalois K M] [NeZero N]
  (fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
      ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
        g • x.val = x.val)

theorem manyNodeLayer_simultaneous (p : Nat.Primes) (hp : GoodPlace d p)
    (hd : p.val ∣ N) (A : σ → Frame (ZMod p.val)) (ha : ∀ s, (A s).det = 1) :
    ∃ g : M ≃ₐ[K] M, ∀ x : Words σ h → ZMod p.val,
      reduceRepresentation hd (manyNodeLayerAct d N M fixed h) g x =
        (tensorMatrix (2*h) (leftFamily (fun i : Option σ =>
          i.elim (1 : Frame (ZMod p.val)) A))).mulVec x := by
  obtain ⟨g,hg,he⟩ := many_simultaneous d p hp A ha
  refine ⟨g.restrictNormal M,?_⟩
  intro x
  rw [manyNodeFiniteAct_agree d h N (NeZero.ne _) M _
    (manyNodeLayerAct_spec d N M fixed) p hd g]
  have eq : (fun i => (reducedPair d p i g).val) =
      (fun i : Option σ => i.elim (1 : Frame (ZMod p.val)) A) := by
    funext i
    cases i with
    | none => rw [hg]; rfl
    | some s => exact he s
  change (tensorMatrix (2*h) (leftFamily (fun i => (reducedPair d p i g).val))).mulVec x = _
  rw [eq]

end
end Q484.JointCrystal
