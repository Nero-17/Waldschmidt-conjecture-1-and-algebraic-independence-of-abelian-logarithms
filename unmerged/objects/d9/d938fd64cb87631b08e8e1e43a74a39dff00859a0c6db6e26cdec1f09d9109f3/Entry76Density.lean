import Q484.Katz.Entry76Realize
import Q484.Crystal.InfPoints

namespace Q484.Katz
open Filter

variable {K : Type} [NormedField K] [DecidableEq K] (W : WeierstrassCurve K)
    {M : Type*}

/-- Closure of curve morphisms under translated differences and constants,
and finiteness of the equalizer of two distinct morphisms. -/
structure Entry76Density (eval : M → W.toAffine.Point → W.toAffine.Point) : Prop where
  difference : ∀ m t, ∃ n, ∀ x, eval n x = eval m (x + t) - eval m x
  constant : ∀ c, ∃ n, ∀ x, eval n x = c
  equalizer : ∀ m n, m ≠ n → {x | eval m x = eval n x}.Finite

variable {W} [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    {eval : M → W.toAffine.Point → W.toAffine.Point}

theorem Entry76Density.rigid (h : Entry76Density W eval) :
    ∀ m t c, (∀ᶠ x in cofinite, eval m (x + t) - eval m x = c) →
      ∀ x, eval m (x + t) - eval m x = c := by
  intro m t c he
  letI : Infinite W.toAffine.Point := Q484.Crystal.infinite_affine_points W.toAffine
  obtain ⟨n,hn⟩ := h.difference m t
  obtain ⟨k,hk⟩ := h.constant c
  have eq : n = k := by
    by_contra hne
    have outside : ∀ᶠ x in cofinite, eval n x ≠ eval k x := by
      filter_upwards [(h.equalizer n k hne).compl_mem_cofinite] with x hx
      exact hx
    obtain ⟨x,hx,hx'⟩ := (he.and outside).exists
    exact hx' ((hn x).trans (hx.trans (hk x).symm))
  intro x
  rw [← hn x,eq,hk]

#print axioms Entry76Density.rigid
end Q484.Katz
