import JMapBridgeN6FiniteSmoothingScalar
import JMapBridgeN6FiniteSmoothingForms
import JMapBridgeN6FiniteSmoothingAlt

namespace Q484.PackSeven
open Q484.Projection Filter Topology
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/- N6Kodaira at the smoothing arguments of n6CompactSmoothingOperator.
Use the same core and its dense inclusions, Dc = D, CH = CU = C.
Insert Rsm,Tsm,Bsm and the eight witnesses below at repr, boundH, boundU,
coreH, coreU, cont, actU and component. The parent supplies the actual
finite-rank Q, fin, bound and approx. It still has to establish symmetry,
the mixed identity and decay of the commutators for that very Q. -/
theorem n6FiniteSmoothingPackage {I E H U W : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (D : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] W)
    (denseH : DenseRange ιH) (denseU : DenseRange ιU)
    (Q : ℕ → E →ₗ[ℝ] E) (fin : ∀ k, FiniteDimensional ℝ (LinearMap.range (Q k)))
    (C : ℝ) (hC : 0 ≤ C) (bound : ∀ k u, ‖Q k u‖ ≤ C * ‖u‖)
    (approx : ∀ u, Tendsto (fun k => Q k u) atTop (𝓝 u)) :
    ∃ (Rsm : ℕ → H → I → E) (Tsm : ℕ → H →L[ℝ] H) (Bsm : ℕ → U →L[ℝ] U),
      (∀ k y, Tsm k y = n6GraphFormMap ιH (Rsm k y)) ∧
      (∀ k, ‖Tsm k‖ ≤ C) ∧ (∀ k, ‖Bsm k‖ ≤ C) ∧
      (∀ v, Tendsto (fun k => n6CoreForm ιH (Rsm k (ιH v))) atTop (𝓝 (ιH v))) ∧
      (∀ u, Tendsto (fun k => Bsm k (ιU u)) atTop (𝓝 (ιU u))) ∧
      (∀ k, Continuous (fun y => n6CoreAlt D ιW (Rsm k y))) ∧
      (∀ k x, Bsm k (ιU x) = ιU (Q k x)) ∧
      (∀ k (v : I → E) i, Rsm k (n6CoreForm ιH v) i = Q k (v i)) := by
  obtain ⟨Bsm,actU,bU,coreU,_⟩ :=
    n6FiniteSmoothingScalar ιU denseU Q fin C bound approx
  have boundU (k : ℕ) : ‖Bsm k‖ ≤ C := (bU k).trans_eq (max_eq_left hC)
  obtain ⟨Tsm,boundH,actH,_,liftCore⟩ :=
    n6FiniteSmoothingForms ιH denseH Q C hC bound approx
  have lifts (k : ℕ) : ∃ R : H → I → E,
      (∀ y, Tsm k y = n6CoreForm ιH (R y)) ∧
      (∀ v : I → E, ∀ i, R (n6CoreForm ιH v) i = Q k (v i)) ∧
      Continuous (fun y => n6CoreAlt D ιW (R y)) := by
    letI : FiniteDimensional ℝ (LinearMap.range (Q k)) := fin k
    have act (v : I → E) : Tsm k (n6CoreForm ιH v) = n6CoreForm ιH (fun i => Q k (v i)) :=
      actH k (WithLp.toLp 2 v)
    obtain ⟨R,repr,component,cont⟩ := n6FiniteSmoothingAlt ιH denseH (Q k) (Tsm k) act
    exact ⟨R,repr,component,cont D ιW⟩
  choose Rsm repr component cont using lifts
  refine ⟨Rsm,Tsm,Bsm,?_,boundH,boundU,liftCore Rsm repr,coreU,cont,actU,component⟩
  intro k y
  exact repr k y

#print axioms n6FiniteSmoothingPackage
end Q484.PackSeven
