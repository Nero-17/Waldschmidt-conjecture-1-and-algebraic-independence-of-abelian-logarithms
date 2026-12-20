import Q484.ChartPhysical.MixedEvalMap
import Q484.ReceivingFull.MixedRename
import Q484.Local.DiscExpansion

namespace Q484.ChartPhysical
open Q484.ReceivingFull Q484.Local MvPolynomial
set_option maxHeartbeats 42000
set_option backward.isDefEq.respectTransparency true
variable {n dim l : ℕ} {T F σ : Type} [Field F]
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (x : F) (A : ℕ) (p : (Fin l → ℕ) → F) (u : Fin n ⊕ T → F)

theorem mixedDiscCoeff (ψ : F →+* ℂ) (J : ℕ) (j : Fin l → ℕ) (hj : (∑ i, j i) ≤ J) :
    ψ (eval u (mixedDiscJet e h x A J p j)) =
      ∑ a ∈ discIndices dim A, discExpansion h (ψ x) ((ψ ∘ u) ∘ e) (ψ ∘ p) j a *
        ∏ r, ((ψ ∘ u) ∘ e) r ^ a r := by
  have he : ψ (eval u (mixedDiscJet e h x A J p j)) =
      eval (ψ ∘ u) (MvPolynomial.map ψ (mixedDiscJet e h x A J p j)) :=
    mixedEvalMap ψ u _
  exact he.trans ((mixedDiscJet_map_eval e h x A J p j ψ (ψ ∘ u)).trans
    (discJet_truncate h (ψ x) ((ψ ∘ u) ∘ e) (ψ ∘ p) j A J hj))

#print axioms mixedDiscCoeff
end Q484.ChartPhysical
