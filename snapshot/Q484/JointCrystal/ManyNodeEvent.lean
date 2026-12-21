import Q484.JointCrystal.ManyNodeBad
import Q484.JointCrystal.ManyNodeBudget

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


variable [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [Normal K M] [Fintype (M ≃ₐ[K] M)] {N : ℕ} [NeZero N]
  (hdv : ∀ p : ↥pool, p.val ∣ N)
  (act : (M ≃ₐ[K] M) →* CoordinateAut (Words σ h) N)
  (ha : ∀ g : L ≃ₐ[K] L, act (g.restrictNormal M) = manyNodeFiniteAct d h N (NeZero.ne _) g)

open Q484.Readout Q484.Smooth Q484.Corners
attribute [local instance] primeFact weierstrassAction

include ha in
theorem manyNode_event_box {m q : ℕ} (f : Fin m ≃ Q484.CrystalFull.Letter σ) (hqN : q ∣ N)
    (hr : 0 < r) (hy : 0 < y) (hp : ∀ p ∈ pool, y ≤ p) (g : M ≃ₐ[K] M)
    (he : complementEvent (fun p : ↥pool => reducedEquationLattice p.val eqns) comp hc
      (fun p => reduceRepresentation (hdv p) act) r g z) :
    let S := samplingSubgroup e pool hqN hdv (fun p => pulledGraph (hc p) (z p))
    let W := (integralSolutions eqns).toAddSubgroup.map (reduceIntegral N)
    let u := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) f)).toAddMonoidHom
    let a := (act g).toAddEquiv.toAddMonoidHom
    g ≠ 1 ∧ ∃ G : L ≃ₐ[K] L, G.restrictNormal M = g ∧
      complementEvent (fun p : ↥pool => reducedEquationLattice p.val eqns) comp hc
        (poolAction d h pool) r ⟨poolGalois d h pool G,G,rfl⟩ z ∧
      ∃ U : (Matrix (Fin m) (Fin m) (ZMod N))ˣ,
        U.val = (manyNodeLetterMatrix d N (NeZero.ne N) G).submatrix f f ∧
        (S.map a).map u = (S.map u).map (curveBoxAction (2*h) U).toAddEquiv.toAddMonoidHom ∧
        FrequencyBudget ((S.map u).map (curveBoxAction (2*h) U).toAddEquiv.toAddMonoidHom)
          (W.map u) (y ^ r) ∧
        ∀ (β : Type) [Fintype β] [DecidableEq β] (κ : (ZMod N)ˣ),
          ∃ p : Subtype (allowedLabels β (S.map u : Set ((Fin (2*h) → Fin m) → ZMod N))) ≃
                Subtype (allowedLabels β ((S.map a).map u : Set ((Fin (2*h) → Fin m) → ZMod N))),
            ∀ l, (p l).val = globalRelabel κ U.val l.val := by
  intro S W u a
  obtain ⟨hne,hb⟩ := actual_event_budget e pool hqN hdv eqns comp hc act r z y hr hy hp g he
  obtain ⟨G,hG,U,hU,hS,hW,labels⟩ := manyNodeLayerBudget d h N M act ha f S W g (y^r) hb
  refine ⟨hne,G,hG,?_,U,hU,hS,hW,labels⟩
  apply (manyNode_bad_lift d pool eqns comp hc r z M hdv act ha G).mp
  rw [hG]
  exact he

end Q484.JointCrystal
