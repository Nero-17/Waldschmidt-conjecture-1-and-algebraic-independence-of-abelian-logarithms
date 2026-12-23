import JMapSevenN6BKLocalDifferential

namespace Q484.Projection
open Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1800000

/- N6Kodaira, local input to the rel argument of N6CreationJet. Substitute
   the actual frame F, metric a, tensor power M and directions w on Ω.
   Supply the first-order chart formulas for D,A and the local Hessian G.
   Use the resulting identity on each chart before identifying sections.
   The global adjoint and annihilation data still require the original
   geometric proofs. Recheck the creation call after those substitutions. -/
theorem n6FrameCommutatorTransfer {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (D A : I → E →ₗ[ℝ] E) (F : E →ₗ[ℝ] (V → ℂ)) (Ω : Set V)
    (a : V → ℝ) (M : ℕ) (w : I → V) (G : I → I → ℝ)
    (ha : ∀ x ∈ Ω, 0 < a x) (hs : ∀ x ∈ Ω, ContDiffAt ℝ 2 a x)
    (hu : ∀ u x, x ∈ Ω → ContDiffAt ℝ 2 (F u) x) :
    let φ := n6FramePotential (fun y => a y ^ M)
    (∀ j u x, x ∈ Ω → F (D j u) =ᶠ[𝓝 x] (fun y => n6Dbar (F u) y (w j))) →
    (∀ i u x, x ∈ Ω → F (A i u) =ᶠ[𝓝 x] n6BKAdj φ (w i) (F u)) →
    (∀ j i x, x ∈ Ω → n6BKHess φ x (w j) (w i) = (G j i : ℂ)) →
    ∀ j i u x, x ∈ Ω → F (D j (A i u)) x = F (A i (D j u) + G j i • u) x := by
  intro φ hD hA hG j i u x hx
  have left : F (D j (A i u)) x = n6Dbar (n6BKAdj φ (w i) (F u)) x (w j) := by
    rw [(hD j (A i u) x hx).eq_of_nhds]
    unfold n6Dbar
    rw [(hA i u x hx).fderiv_eq (𝕜 := ℝ)]
  have right : F (A i (D j u)) x =
      n6BKAdj φ (w i) (fun y => n6Dbar (F u) y (w j)) x := by
    rw [(hA i (D j u) x hx).eq_of_nhds]
    unfold n6BKAdj n6BKPartial
    rw [(hD j u x hx).fderiv_eq (𝕜 := ℝ), (hD j u x hx).eq_of_nhds]
  have comm := (n6BKLocalDifferential a (F u) M x (ha x hx) (hs x hx)
    (hu u x hx)).1 (w j) (w i)
  rw [left, map_add, Pi.add_apply, right, map_smul, Pi.smul_apply, Complex.real_smul,
    ← hG j i x hx, add_comm]
  exact sub_eq_iff_eq_add.mp comm

#print axioms n6FrameCommutatorTransfer
end Q484.Projection
