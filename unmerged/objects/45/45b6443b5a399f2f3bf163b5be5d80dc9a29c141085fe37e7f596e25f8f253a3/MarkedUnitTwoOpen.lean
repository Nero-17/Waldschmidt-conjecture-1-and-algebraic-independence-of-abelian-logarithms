import Q484.HeightFull.MarkedUnitTwoFrames
namespace Q484.Height.MarkedUnit
open Filter Topology
variable {E G X : Type} [AddCommGroup E] [AddCommGroup G] [TopologicalSpace X]
theorem twoOpen_transition (q : ℂ) (u : ℂ →+ E) (hq : u q ≠ 0)
    (S : ℂ → ℂ) (zeros : ∀ z, S z = 0 ↔ u z = 0)
    (i : Additive ℂˣ →+ G) (b origin pole : E → G) (p : E → ℂ)
    (toX : E → X) (cont : Continuous (fun z => toX (u z)))
    (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
    (hzero : toX 0 ∈ U) (hpole : toX (-u q) ∈ V)
    (pos : ∀ a, toX a ∈ U → a ≠ 0 → a + u q ≠ 0 →
      ∃ l : ℂˣ, b a = origin a + i (Additive.ofMul l) ∧ (l : ℂ) = p a)
    (neg : ∀ a, toX a ∈ V → a ≠ 0 → a + u q ≠ 0 →
      ∃ l : ℂˣ, b a = pole a + i (Additive.ofMul l) ∧ (l : ℂ) * p (a + u q) = 1) :
    ∀ x, ∀ᶠ z in 𝓝 x, S z ≠ 0 → S (z+q) ≠ 0 →
      ∃ l : ℂˣ, b (u z) = twoFrames (u q) b origin pole (u x) (u z) + i (Additive.ofMul l) ∧
        (l : ℂ) * divisorParameter S (p ∘ u) (x+q) (z+q) = divisorParameter S (p ∘ u) x z := by
  apply twoFrames_transition q u hq S zeros i b origin pole p
  · intro x hx
    have hx' : toX (u x) ∈ U := hx.symm ▸ hzero
    filter_upwards [cont.continuousAt.preimage_mem_nhds (hu.mem_nhds hx')] with z hz a c
    rw [map_add] at c
    exact pos _ hz a c
  · intro x hx
    have hx' : toX (u x) ∈ V := by rw [hx]; exact hpole
    filter_upwards [cont.continuousAt.preimage_mem_nhds (hv.mem_nhds hx')] with z hz a c
    rw [map_add] at c ⊢
    exact neg _ hz a c
#print axioms twoOpen_transition
end Q484.Height.MarkedUnit
