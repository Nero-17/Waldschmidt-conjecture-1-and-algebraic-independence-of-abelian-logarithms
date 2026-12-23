import JMapBridgeN6AtlasFrameSeparation
import JMapBridgeN6AtlasBumpPartition
import JMapBridgeN6AtlasMultiplierLift

namespace Q484.PackSeven

/- N6Kodaira, TeX 854. Supply sep, L, act and part to n6AtlasAdjoint
with local weights fun k l y => χ l (p k y). The geometric atlas must
provide both chart inverses, the nonvanishing frame, faithful section
evaluation, positive bump cover and section closure under multiplication.
Smoothness, compact support and the integral formulas remain separate. -/
theorem n6AtlasNormalizedLift {E X V α : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype α] (F : α → E →ₗ[ℝ] (V → ℂ)) (Ω : α → Set V)
    (U : α → Set X) (e : α → X → V) (p : α → V → X)
    (S : E → X → ℂ) (r : α → X → ℂ)
    (cover : ∀ x, ∃ k, x ∈ U k)
    (maps : ∀ k x, x ∈ U k → e k x ∈ Ω k)
    (back : ∀ k y, y ∈ Ω k → p k y ∈ U k)
    (rightInv : ∀ k y, y ∈ Ω k → e k (p k y) = y)
    (leftInv : ∀ k x, x ∈ U k → p k (e k x) = x)
    (inj : Function.Injective S) (zero : S 0 = 0)
    (frame : ∀ k u x, x ∈ U k → S u x = r k x * F k u (e k x))
    (nz : ∀ k x, x ∈ U k → r k x ≠ 0)
    (ρ : α → X → ℝ) (hn : ∀ l x, 0 ≤ ρ l x) (hp : ∀ x, ∃ l, 0 < ρ l x) :
    let χ := fun l x => ρ l x / ∑ i, ρ i x
    (∀ l u, ∃ v, ∀ x, S v x = (χ l x : ℂ) * S u x) →
    (∀ u, (∀ k y, y ∈ Ω k → F k u y = 0) → u = 0) ∧
    ∃ L : α → E →ₗ[ℝ] E,
      (∀ l u x, S (L l u) x = (χ l x : ℂ) * S u x) ∧
      (∀ k l u y, y ∈ Ω k → F k (L l u) y = (χ l (p k y) : ℂ) * F k u y) ∧
      (∀ k y, y ∈ Ω k → ∑ l, χ l (p k y) = 1) := by
  intro χ closedMul
  have sep := n6AtlasFrameSeparation F Ω U e S r cover maps inj zero frame
  have part : ∀ x, ∑ l, χ l x = 1 := (n6AtlasBumpPartition ρ hn hp).1
  have localMul : ∀ l u, ∃ v, ∀ k y, y ∈ Ω k →
      F k v y = (χ l (p k y) : ℂ) * F k u y := by
    intro l u
    obtain ⟨v, hv⟩ := closedMul l u
    refine ⟨v, ?_⟩
    intro k y hy
    have hx := back k y hy
    have h := hv (p k y)
    rw [frame k v _ hx, frame k u _ hx, rightInv k y hy, mul_left_comm (χ l (p k y) : ℂ)] at h
    exact mul_left_cancel₀ (nz k _ hx) h
  obtain ⟨L, act⟩ := n6AtlasMultiplierLift F Ω sep (fun k l y => χ l (p k y)) localMul
  refine ⟨sep, L, ?_, act, fun k y _ => part (p k y)⟩
  intro l u x
  obtain ⟨k, hx⟩ := cover x
  rw [frame k (L l u) x hx, frame k u x hx, act k l u _ (maps k x hx), leftInv k x hx]
  exact mul_left_comm _ _ _

#print axioms n6AtlasNormalizedLift
end Q484.PackSeven
