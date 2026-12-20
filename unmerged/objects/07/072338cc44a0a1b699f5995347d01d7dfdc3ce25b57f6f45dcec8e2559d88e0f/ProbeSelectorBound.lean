import Q484.Spectral.FullDiagonal

namespace Q484.Spectral
open Real
open scoped Classical

theorem probeSelector_ne_zero (S : Type) :
    fullDiagonal (Set.univ : Set S) (ZMod 2) ≠ 0 :=
  fullDiagonal_ne_zero _ _

theorem probeSelectorBound {Γ : Type*} {Δ : Set (ℝ × ℝ) → ℝ}
    (F : Γ → WholePlane Δ) (diag : ∀ γ, (F γ).diagonals)
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (p : S → ℝ × ℝ) (hp : Function.Injective p) (ap : 0 < Δ (Set.range p)) (γ : Γ) :
    Δ (Set.range p) * (log (((F γ).atSites S p hp ap).value
      (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2))) / log 2) = Δ (Set.range p) := by
  have h := diag γ S p hp ap Set.univ Set.univ_nonempty (ZMod 2)
  rw [Set.image_univ, ZMod.card, Nat.cast_ofNat,
    div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_one] at h
  exact h

end Q484.Spectral
