import Q484.HeightFull.OrbitDeleted
import Q484.HeightFull.OrbitShiftLocal
namespace Q484.Height
open Q484.Crystal Finset MarkedProjection
open scoped Classical
noncomputable section
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
  {K : Type} [NormedField K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) (emb : B →+ W.Point)
  {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, M i → B)

theorem orbitShiftPureLambda (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (orbitDeleted D)) :
    let Y := fun s i => t (orbitPurePoint β (z ∘ e.symm) s i)
    Good (p (orbitMarkedPoint Q basis (z ∘ e.symm))) D ∧
    (∀ s i, Y s i ≠ 0 ∧ emb (Y s i) ≠ 0 ∧
      Real.log (max 1 ‖affineCoords W (emb (Y s i)) false‖) / 2 ≤ Real.log ‖(N : K)‖⁻¹) ∧
    MarkedUnit.rowLambda (fun j : Bool × Fin 2 =>
      affineCoords W (emb (Y j.1 j.2)) false) ≤ 4 * Real.log ‖(N : K)‖⁻¹ := by
  intro Y
  have hl := orbitShiftLocalLambda e Q basis β p t W emb (orbitDeleted D) z hz
  refine ⟨((orbitDeleted_good D _ Y).mp ?_).1,?_,?_⟩
  · intro j hj
    exact (hl j _ hj).1 (by cases j <;> rfl)
  · intro s i
    have h := hl (.inr (s,i)) 0 (by simp)
    simpa only [sub_zero] using h
  · have h := orbitShiftLocalRowLambda e Q basis β p t W emb (orbitDeleted D) z hz
      (fun j : Bool × Fin 2 => Sum.inr j) (fun _ => 0) (fun j => by cases j; simp)
    simpa [orbitShiftActual,Y] using h

theorem orbitShiftArchRadius (N : ℕ) [NeZero N] {C : ℝ} (hC : 0 ≤ C) :
    let ε := (16 * (C + 1) * N)⁻¹
    0 < ε ∧ 16*C*ε*N ≤ 1 ∧
      Real.log ε⁻¹ = Real.log (16 * (C+1)) + Real.log N := by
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
