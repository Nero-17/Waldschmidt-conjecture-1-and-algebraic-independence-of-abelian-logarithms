import Q484.Spectral.FlatCost
import Q484.Spectral.SJPlaneN7

namespace Q484.Spectral
open Q484.Tensor Real

theorem sjPlanePrice23 {Δ : Set (ℝ × ℝ) → ℝ} (F : FlatCost Δ)
    (positive : ∀ A, 0 ≤ Δ A)
    (collapse : ∀ (S : Type) [Fintype S] (y : ℝ × ℝ)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      V ≠ 0 → F.cost S (fun _ => y) D V = 0)
    (move : ∀ (S : Type) [Fintype S] (x y : S → ℝ × ℝ)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      F.cost S y D V ≤ F.cost S x D V +
        ∑ i, cartesianLength (x i) (y i) * (log (Fintype.card (D i)) / log 2))
    (wire : ∀ y z : ℝ × ℝ, y ≠ z →
      F.cost Bool (fun b => if b then z else y) (fun _ => ZMod 2)
        (fun u => wireEnd (u false) (u true)) = cartesianLength y z) :
    SJPlaneN7 F.cost := by
  refine ⟨collapse, move, ?_, wire⟩
  intro R _ _ y hy
  obtain ⟨H,t,n⟩ := F.normal R y hy
  refine ⟨H,t,?_,?_⟩
  · rw [n.selector (F.binary R y hy)]
    exact positive _
  · intro I _ g D _ V hv
    exact n.placed g D V hv

#print axioms sjPlanePrice23
end Q484.Spectral
