import Q484.ChartPhysical.MixedDiscCoeff
import Q484.ReceivingFull.MixedRename
import Q484.Readout.NodeComposition
import Q484.Readout.NodeJetCore

namespace Q484.ChartPhysical
open Q484.Readout Q484.ReceivingFull Q484.Local Q484.FourierCut Filter Topology MvPolynomial
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {n dim l : ℕ} {T F σ : Type} [Field F]
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (x : F) (A : ℕ) (p : (Fin l → ℕ) → F) (u : Fin n ⊕ T → F)

theorem mixedDiscSeries (ψ : F →+* ℂ)
    (P : (Fin dim → ℕ) → MvPolynomial (Unit ⊕ σ) F)
    (z : (Fin l → ℂ) → Unit ⊕ σ → ℂ) (v : Fin l → Fin l → ℂ) (c : Fin l → ℂ)
    (f : (Fin l → ℂ) → ℂ)
    (hp : ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ), HasSum (fun k => ψ (p k) * ∏ i, ξ i ^ k i) (f ξ))
    (hr : ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ), ∀ᶠ w in 𝓝 (0 : Fin dim → ℂ),
      let Z := z (c + ∑ i, ξ i • v i)
      HasSum (fun a : Fin dim → ℕ => (Z (.inl ()) ^ (∑ i, a i) *
        eval Z (MvPolynomial.map ψ (P a))) * ∏ r, w r ^ a r)
         (f (fun i => eval (Sum.elim ξ w) (discAtIdentity h (ψ x) ((ψ ∘ u) ∘ e) i))))
    (J : (Fin l → ℕ) → ℕ) (hJ : ∀ j, (∑ i, j i) ≤ J j) :
    ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ),
      HasSum (fun j => ψ (eval u (mixedDiscJet e h x A (J j) p j)) * ∏ i, ξ i ^ j i)
        (conjugatePolynomial ψ (nodeDiscPoly A (discParameter (u ∘ e)) P) z
          (c + ∑ i, ξ i • v i)) := by
  let R := fun (ξ : Fin l → ℂ) (a : Fin dim → ℕ) =>
    let Z := z (c + ∑ i, ξ i • v i)
    Z (.inl ()) ^ (∑ i, a i) * eval Z (MvPolynomial.map ψ (P a))
  have hs := nodeComposition h (ψ x) ((ψ ∘ u) ∘ e) (ψ ∘ p) f hp
  have hex := nodeExtract_disc _ R _ hs hr A
  filter_upwards [hex] with ξ hξ
  unfold conjugatePolynomial
  rw [nodeDiscPoly_eval]
  have H := hξ ((ψ ∘ u) ∘ e)
  have hrhs :
      (∑ a ∈ discIndices dim A, (∏ r, ψ (discParameter (u ∘ e) (.inl r)) ^ a r) *
        z (c + ∑ i, ξ i • v i) (.inl ()) ^ (∑ i, a i) *
        eval (z (c + ∑ i, ξ i • v i)) (MvPolynomial.map ψ (P a))) =
      ∑ a ∈ discIndices dim A, R ξ a * ∏ r, ((ψ ∘ u) ∘ e) r ^ a r := by
    apply Finset.sum_congr rfl
    intro a _
    simp only [R, discParameter, Function.comp_apply]
    ring
  rw [hrhs]
  exact H.congr_fun (fun j => congrArg (fun r : ℂ => r * ∏ i, ξ i ^ j i) (mixedDiscCoeff e h x A p u ψ (J j) j (hJ j)).symm)

#print axioms mixedDiscSeries
end Q484.ChartPhysical
