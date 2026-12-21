import JUAppRoot


namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open Q484.MovingCompare Q484.Scales Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Smooth Q484.Readout
open scoped Classical

theorem route_card_le_bits25 {S : Type} (route : Finset S)
    (D : S → Type) [∀ i, Fintype (D i)] (bit : S → ℕ)
    (encode : ∀ i, D i ↪ (Fin (bit i) → Fin 2)) :
    (∏ i ∈ route, Fintype.card (D i)) ≤ 2 ^ (∑ i ∈ route, bit i) := by
  classical
  induction route using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    apply Nat.mul_le_mul _ ih
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_embedding (encode i)

noncomputable def rootEncodingOfCard {S : Type}
    (D : S → Type) [∀ i, Fintype (D i)]
    (route : Finset S) (bits : ℕ)
    (hc : (∏ i ∈ route, Fintype.card (D i)) ≤ 2 ^ bits) :
    (∀ i : ↥route, D i.val) ↪ (Fin bits → Fin 2) := by
  classical
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_pi]
  rw [← Finset.prod_attach] at hc
  exact hc

set_option maxHeartbeats 1800000 in
theorem uniform_from_ATG25_root_local_codes {S J : Type} [Fintype S] [Fintype J]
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
    {E : Type} [Fintype E] (root : U) (route : E → Finset S) (length : E → ℝ) (bit : S → ℕ)
    (path : ∀ i, cartesianLength (x root) (x (e i)) ≤ ∑ k, if i ∈ route k then length k else 0)
    (hl : ∀ k, 0 ≤ length k)
    (hbit : ∀ i, Fintype.card (D i) ≤ 2 ^ bit i)
    (budget : (∑ k, length k * ((∑ i ∈ route k, bit i) : ℝ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        L * patternEntropy ρ := by
  have localCode : ∀ i, D i ↪ (Fin (bit i) → Fin 2) := by
    intro i
    apply Classical.choice
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_fun, Fintype.card_fin] using hbit i
  exact uniform_from_ATG25_root_encoding p hp support A ha hs D read
    Z G b q hZ hG hq source ref plane M L e x he tree root route length
    (fun k => ∑ i ∈ route k, bit i) path hl
    (fun k => rootEncodingOfCard D (route k) _
      (route_card_le_bits25 (route k) D bit localCode))
    (by simpa only [Nat.cast_sum] using budget)
end Q484.Crystal.NeroFirstCopy

