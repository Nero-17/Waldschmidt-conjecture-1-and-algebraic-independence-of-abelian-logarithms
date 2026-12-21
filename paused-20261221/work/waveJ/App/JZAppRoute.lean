import JWAppRoute


namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open Q484.MovingCompare Q484.Scales Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Smooth Q484.Readout
open scoped Classical

theorem root_read_card25 {S J : Type} [Fintype J]
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (i : S) :
    Fintype.card (D i) = ∏ j : {j // i ∈ support j}, Fintype.card (A j.val) := by
  let e : (∀ j, i ∈ support j → A j) ≃ (∀ j : {j // i ∈ support j}, A j.val) :=
    { toFun := fun f j => f j.val j.property
      invFun := fun f j h => f ⟨j, h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr ((read i).trans e), Fintype.card_pi]

theorem root_read_unused25 {S J : Type} [Fintype J]
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (i : S) (hi : ∀ j, i ∉ support j) : Fintype.card (D i) = 1 := by
  rw [root_read_card25 support A D read i]
  exact Finset.prod_eq_one (fun j _ => (hi j.val j.property).elim)

set_option maxHeartbeats 1800000 in
theorem uniform_from_ATG25_root_support_bits {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (source : n7PositiveExtension) (ref : ATG58Boundary71Plane25)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw)
    (M L : ℝ) {U : Type} [Fintype U] (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) (tree : TreeSpan x Set.univ L)
    {E : Type} [Fintype E] (root : U) (route : E → Finset S) (length : E → ℝ)
    (path : ∀ i, cartesianLength (x root) (x (e i)) ≤ ∑ k, if i ∈ route k then length k else 0)
    (hl : ∀ k, 0 ≤ length k)

    (budget : (∑ k, length k * (∑ i ∈ route k, (log (∏ j : {j // i ∈ support j}, Fintype.card (A j.val) : ℕ) / log 2 + 1))) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M + ρ * (siteDiameter p * (log (∏ i : S, ∏ j : {j // i ∈ support j}, Fintype.card (A j.val) : ℕ) / log 2)) +
        L * patternEntropy ρ := by
  have hcard := root_read_card25 support A D read
  have hb : (∑ k, length k * (∑ i ∈ route k, (log (Fintype.card (D i)) / log 2 + 1))) ≤ M := by
    simpa only [hcard] using budget
  have htotal : Fintype.card (∀ i, D i) =
      ∏ i : S, ∏ j : {j // i ∈ support j}, Fintype.card (A j.val) := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl (fun i _ => hcard i)
  simpa only [htotal] using
    uniform_from_ATG25_root_rounded_bits p hp support A ha hs D read Z G b q hZ hG hq
      source ref plane M L e x he tree root route length path hl hb

end Q484.Crystal.NeroFirstCopy
