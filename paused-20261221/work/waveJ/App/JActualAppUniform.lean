import JActualAppOriginal
import JTree1606Aux

namespace Q484.Spectral
open Q484.Unnumbered20 Real Q484.Tensor Q484.OneEquation Q484.Perimeter
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem actualUniform29 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {S J T : Type} [Fintype S] [Nontrivial S] [Fintype J] [Fintype T]
    (support : J → Set S) (B : J → Type) [∀ j, Fintype (B j)]
    (hb : ∀ j, 0 < Fintype.card (B j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ j, Fintype (D j)]
    (read : ∀ j, D j ≃ (∀ k, j ∈ support k → B k))
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (inc : S ↪ T) (y : T → ℝ × ℝ) (hy : ∀ j, y (inc j) = p j)
    (Z G : (∀ j, D j) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (M L : ℝ) (hq : 0 < q) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (tree : TreeSpan y Set.univ L)
    (main : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      f.cost S p D (fun z => (Z z : ℂ)) ≤ M) :
    let Y := originalIndicator support B D read
    let ε := frob (Y-Z-G) / frob Y
    let ρ := log (1+3*ε) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 → (∑ j, (log (Fintype.card (B j)) / log 2) * Q484.Tensor.δ (p '' support j)) ≤
      M + ρ * (siteDiameter p * (log (Fintype.card (∀ j, D j)) / log 2)) + L * patternEntropy ρ := by
  let e := Fintype.equivFin S
  letI : Nontrivial (Fin (Fintype.card S)) := e.injective.nontrivial
  let x := fun j => p (e.symm j)
  have he : ∀ j, x (e j) = p j := fun j => congrArg p (e.symm_apply_apply j)
  have hd : siteDiameter x = siteDiameter p := by
    unfold siteDiameter
    apply congrArg sSup
    ext z
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨(e.symm i,e.symm j),rfl⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨(e i,e j),by simp [x]⟩
  have hdiam : 0 ≤ siteDiameter p := by
    obtain ⟨j⟩ := (inferInstance : Nonempty S)
    exact (Real.sqrt_nonneg _).trans (length_le_siteDiameter p j j)
  have hcard : 0 ≤ log (Fintype.card (∀ j, D j)) := by
    letI : ∀ k, Nonempty (B k) := fun k => Fintype.card_pos_iff.mp (hb k)
    letI : ∀ j, Nonempty (D j) := fun j =>
      ⟨(read j).symm (fun k _ => Classical.arbitrary (B k))⟩
    exact log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := ∀ j, D j))))
  refine actualOriginal29 extension comparison boundary e.toEmbedding support B hb hs D read
    p x he (hp.comp e.symm.injective) Z G b q hZ hG M _ L hq hM
    (mul_nonneg hdiam (div_nonneg hcard (log_nonneg (by norm_num)))) hL ?_ ?_
  · rw [hd]
  · intro f hf
    exact ⟨completeAuxCopy1606 f hf (e.symm.toEmbedding.trans inc) y x
      (fun j => hy (e.symm j)) tree, main f hf⟩

#print axioms actualUniform29
end Q484.Spectral
