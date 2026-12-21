import JActualMilneMeshCost
import JOrdinaryAppLift
import Q484.Main.LogarithmsRankFromATG25
namespace Q484.Spectral
open Real Q484.Tensor
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 900000
noncomputable def milneFoldedBits {r R : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) {S : Type} [Fintype S]
    (snap : ↥(latticeLocations (P R)) → S) : ℝ :=
  ∑ s, log (Fintype.card (incidenceBasis snap (latticeBoundaryAlphabet (P R)) s)) / log 2

theorem milnePortBitsBound {r R : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) {S : Type} [Fintype S]
    (snap : ↥(latticeLocations (P R)) → S) {B : ℝ} (bits : milneFoldedBits P snap ≤ B) :
    (∑ u : N6Port P R, log (Fintype.card (n6PortDim P u)) / log 2) ≤ B :=
  (n6PortBits P snap).2.trans_le bits

theorem milnePortCost (extension : atg33Placement25) (comparison : atg34Comparison25)
    {r R : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hr : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (V : (∀ u : N6Port P R, n6PortDim P u) → ℂ)
    {C M : ℝ} {N : ℕ} (hv : V ≠ 0) :
    let snap := latticeMeshMap (P R) x origin hr hδ
    let physical := fun u : N6Port P R => latticePhysical (P R) x origin
      (latticeFreeLocation (P R) u.1 u.2.1 u.2.2.2)
    milneFoldedBits P snap ≤ C * N →
    (∀ U ∈ n6CatTargets, ∀ p : ℝ × ℝ → U.Y,
      (∀ a b, U.dist (p a) (p b) ≤ cartesianLength a b) →
      U.cost (N6Port P R) (p ∘ physical) (n6PortDim P) V ≤ M) →
    ∀ T ∈ n6CompleteTargets, ∀ q : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → T.Y,
      (∀ a b, T.dist (q a) (q b) ≤ cartesianLength a.val b.val) →
      T.cost (N6Port P R) (q ∘ n6PortSite P snap) (n6PortDim P) V ≤ M + 2 * δ * (C * N) := by
  intro snap physical bits moving T ht q hq
  obtain ⟨U,hu,_,e,he,hprice⟩ := ordinaryIsometricLift extension comparison T ht
  have kir : U.kirszbraun := by
    obtain ⟨m,complete,point,metric,geo⟩ := hu.2
    exact Q484.Unnumbered.planeExtensionN6 U metric (Q484.Unnumbered.catPlaneN6 geo)
  obtain ⟨p,hp,short⟩ := kir ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) Subtype.val (e ∘ q) (fun a b =>
    (he (q a) (q b)).trans_le (hq a b))
  rw [← hprice (N6Port P R) (q ∘ n6PortSite P snap) (n6PortDim P) V]
  have ord : U.ordinary := hu.1
  refine (ord.transport _ (p ∘ physical) _ _ V hv).trans (add_le_add (moving U hu p short) ?_)
  have pos := (n6PortBits P snap).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (milnePortBitsBound P snap bits) (by positivity : 0 ≤ 2 * δ))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  have hcard : (1 : ℝ) ≤ (Fintype.card (n6PortDim P u) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (n6PortDim P u) from pos u)
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Real.log_nonneg hcard) (Real.log_nonneg (by norm_num)))
  let y := latticeFreeLocation (P R) u.1 u.2.1 u.2.2.2
  change U.dist (p (latticePhysical (P R) x origin y)) ((e ∘ q) (snap y)) ≤ 2 * δ
  rw [← hp]
  exact (short _ _).trans (latticeMeshMap_length (P R) x origin hr hδ y)

end Q484.Spectral
