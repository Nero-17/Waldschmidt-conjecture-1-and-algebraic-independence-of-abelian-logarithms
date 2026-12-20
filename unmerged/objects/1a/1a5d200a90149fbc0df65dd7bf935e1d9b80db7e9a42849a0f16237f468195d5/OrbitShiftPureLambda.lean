import Q484.HeightFull.OrbitDeleted
import Q484.HeightFull.OrbitShiftLocal
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
#print axioms orbitShiftLocalLambda
#print axioms orbitShiftLocalRowLambda
#print axioms orbitShiftLocalMixed
theorem orbitShiftPureLambda {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
    {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
    (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N U ≃+ ZMod N × ZMod N)
    (p : E →+ (I → B)) (t : U →+ B)
    {K : Type} [NormedField K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [WeierstrassCurve.IsElliptic W] (emb : B →+ W.Point)
    {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, M i → B)
    (z : Fin d → ZMod N)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (MarkedProjection.orbitDeleted D)) (s : Bool) (i : Fin 2) :
    let P := orbitShiftActual e Q basis β p t z (.inr (s,i))
    P ≠ 0 ∧ emb P ≠ 0 ∧
      Real.log (max 1 ‖affineCoords W (emb P) false‖) / 2 ≤ Real.log ‖(N : K)‖⁻¹ := by
  simpa only [sub_zero] using orbitShiftLocalLambda e Q basis β p t W emb
    (MarkedProjection.orbitDeleted D) z hz (.inr (s,i)) 0 (by simp)

theorem orbitShiftPureTotal {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
    {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
    (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N U ≃+ ZMod N × ZMod N)
    (p : E →+ (I → B)) (t : U →+ B)
    {K : Type} [NormedField K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [WeierstrassCurve.IsElliptic W] (emb : B →+ W.Point)
    {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, M i → B)
    (z : Fin d → ZMod N)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (MarkedProjection.orbitDeleted D)) :
    MarkedUnit.rowLambda (fun j : Bool × Fin 2 =>
      affineCoords W (emb (orbitShiftActual e Q basis β p t z (.inr j))) false) ≤
      4 * Real.log ‖(N : K)‖⁻¹ := by
  have h := orbitShiftLocalRowLambda e Q basis β p t W emb (MarkedProjection.orbitDeleted D) z hz
      (fun j : Bool × Fin 2 => Sum.inr j) (fun _ => 0) (fun j => by cases j; simp)
  norm_num at h ⊢
  exact h

#print axioms orbitShiftPureTotal
theorem orbitShiftArchRadius (N : ℕ) [NeZero N] {C : ℝ} (hC : 0 ≤ C) :
    let ε := (16 * (C + 1) * N)⁻¹
    0 < ε ∧ 16*C*ε*N ≤ 1 ∧
      Real.log ε⁻¹ = Real.log (16 * (C+1)) + Real.log N := by
  have hn : 0 < N := NeZero.pos N
  intro ε
  refine ⟨by unfold ε; positivity,?_,?_⟩
  · rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right
      (show 16*C*(N:ℝ) ≤ 16*(C+1)*N by gcongr; linarith)
      (show 0 ≤ ε by unfold ε; positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  · unfold ε
    rw [inv_inv,Real.log_mul (by positivity) (by positivity)]

end
#print axioms orbitShiftArchRadius
#print axioms orbitShiftPureLambda
end Q484.Height
