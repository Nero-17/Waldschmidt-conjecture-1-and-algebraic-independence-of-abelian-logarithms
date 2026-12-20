import Q484.ReceivingFull.MixedRename
import Q484.Local.DiscExpansion

namespace Q484.ChartPhysical
open Q484.ReceivingFull Q484.Local MvPolynomial
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {n dim l : ℕ} {T F σ : Type} [Field F]
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (x : F) (A : ℕ) (p : (Fin l → ℕ) → F) (u : Fin n ⊕ T → F)

private theorem mixedEvalMap {I : Type} (ψ : F →+* ℂ) (v : I → F) (Q : MvPolynomial I F) :
    ψ (eval v Q) = eval (ψ ∘ v) (MvPolynomial.map ψ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, MvPolynomial.map_X, eval_X, ha, Function.comp_apply]

theorem mixedDiscCoeff (ψ : F →+* ℂ) (J : ℕ) (j : Fin l → ℕ) (hj : (∑ i, j i) ≤ J) :
    ψ (eval u (mixedDiscJet e h x A J p j)) =
      ∑ a ∈ discIndices dim A, discExpansion h (ψ x) (ψ ∘ u ∘ e) (ψ ∘ p) j a *
        ∏ r, (ψ ∘ u ∘ e) r ^ a r := by
  run_tac do dbg_trace "START 24"
  have he : ψ (eval u (mixedDiscJet e h x A J p j)) =
      eval (ψ ∘ u) (MvPolynomial.map ψ (mixedDiscJet e h x A J p j)) :=
    mixedEvalMap ψ u _
  run_tac do dbg_trace "START 27"
  have hmap := mixedDiscJet_map_eval e h x A J p j ψ (ψ ∘ u)
  run_tac do dbg_trace "START 28"
  have hassoc : ((ψ ∘ u) ∘ e) = (ψ ∘ u ∘ e) := rfl
  run_tac do dbg_trace "START 29"
  rw [he, hmap, hassoc]
  run_tac do dbg_trace "START 30"
  exact discJet_truncate h (ψ x) (ψ ∘ u ∘ e) (ψ ∘ p) j A J hj

#print axioms mixedDiscCoeff
end Q484.ChartPhysical
