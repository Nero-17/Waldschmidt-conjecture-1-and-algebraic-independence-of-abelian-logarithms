import Q484.SignedFull.SingleNodeHalf
import Q484.Criterion.DiscBadCount

namespace Q484.HeightGrid
open Finset

theorem rank83SampleGrid {G : Type} [AddGroup G] [Fintype G] [DecidableEq G]
    (S bad chart : Finset G) (c r N : ℕ) (φ : Equiv.Perm G)
    (hS : ∀ x, (S.filter fun y => x+y ∈ bad).card ≤ c)
    (hc : chart.card * N^2 ≤ (r+2) * Fintype.card G) :
    let marked := univ.filter fun y => φ y ∈ bad
    S.card * marked.card ≤ Fintype.card G * c ∧
    S.card * (marked ∪ chart).card * N^2 ≤
      Fintype.card G * (c * N^2 + S.card * (r+2)) := by
  intro marked
  have hs := Finset.sum_le_sum (s := (univ : Finset G)) (fun x _ => hS x)
  have he (a : G) :
      (∑ y : G, if y+a ∈ bad then 1 else 0 : ℕ) = marked.card := by
    unfold marked
    rw [Finset.card_filter]
    let f := fun x => if x ∈ bad then (1 : ℕ) else 0
    exact (Equiv.sum_comp (Equiv.addRight a) f).trans (Equiv.sum_comp φ f).symm
  simp only [Finset.card_filter] at hs
  rw [Finset.sum_comm] at hs
  simp only [he,Finset.sum_const,card_univ,smul_eq_mul] at hs
  refine ⟨hs,?_⟩
  calc
    _ ≤ S.card * (marked.card + chart.card) * N^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))
    _ = S.card * marked.card * N^2 + S.card * (chart.card * N^2) := by ring
    _ ≤ (Fintype.card G * c) * N^2 + S.card * ((r+2)*Fintype.card G) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_left _ hc)
    _ = _ := by ring
#print axioms rank83SampleGrid
open scoped Classical
theorem rank83SampleKeep {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S bad : Finset G) (chart : Finset (Multiplicative G)) (c r N : ℕ)
    (ok : G → Prop) (keep : Multiplicative G → Prop)
    (hS : ∀ x, (S.filter fun y => x+y ∈ bad).card ≤ c)
    (hc : chart.card * N^2 ≤ (r+2) * Fintype.card (Multiplicative G))
    (ho : ∀ y ∉ bad, ok y) (hk : ∀ y ∉ chart, keep y) :
    ∃ exc : Finset G, S.card * exc.card * N^2 ≤
      Fintype.card G * (c * N^2 + S.card * (r+2)) ∧
      ∀ y ∉ exc, keep (Multiplicative.ofAdd y) ∧ ok y := by
  let e : Multiplicative G ≃ G := ⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ => rfl, fun _ => rfl⟩
  have hc' : (chart.map e.toEmbedding).card * N^2 ≤ (r+2) * Fintype.card G := by
    rw [Finset.card_map, ← Fintype.card_congr e]
    exact hc
  refine ⟨_,(rank83SampleGrid S bad (chart.map e.toEmbedding) c r N (Equiv.refl G) hS hc').2,?_⟩
  intro y hy
  constructor
  · apply hk
    intro h
    exact hy (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨Multiplicative.ofAdd y,h,rfl⟩))
  · apply ho
    intro h
    exact hy (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
#print axioms rank83SampleKeep
end Q484.HeightGrid

namespace Q484.Height
open Q484.Crystal Q484.HeightGrid Q484.Scales Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.Criterion Filter Finset
open scoped Classical
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d ≃ SingleCol I (PairIndex I))
    {K : I → Type} [∀ i, Fintype (K i)]
theorem singleWindowKeep83 :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ {E B : Type} [AddCommGroup E] [AddCommGroup B]
      (P Q : E) (hQ : N • Q = P)
      (basis : killedBy N E ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (p : E →+ (I → B)) (mark : ∀ i, K i → B)
      (row : ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N p z)),
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {d₀ : ℕ} (idx : Fin d₀ ≃ Col I (PairIndex I))
      (keep : Multiplicative (Fin d₀ → ZMod N) → Prop) (chart : Finset Y),
    let π := e.symm ∘ collapseCol ∘ idx
    chart.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y →
    (∀ y ∉ chart, keep (Multiplicative.ofAdd (y.toAdd ∘ π))) →
    ∃ exc : Finset Y, exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      ∀ y ∉ exc, keep (Multiplicative.ofAdd (y.toAdd ∘ π)) ∧
        manyNodeDoubleRows P Q hQ basis β β idx (manyNodeDoubleGood p mark) (y.toAdd ∘ π) := by
  filter_upwards [chosenTowerSingleHalf (K:=K) e] with m half
  intro k hk nz N E B _ _ P Q hQ basis β p mark row Y d₀ idx keep chart π hc valid
  obtain ⟨bad,hb,good,_⟩ := half k hk P Q hQ basis β p mark row
  refine ⟨bad ∪ chart,?_,?_⟩
  · refine (Nat.mul_le_mul_right _ (Finset.card_union_le bad chart)).trans ?_
    linarith only [hb,hc]
  intro y hy
  refine ⟨valid y (fun h => hy (mem_union_right _ h)),?_⟩
  have h := good y (fun h => hy (mem_union_left _ h))
  have he : (y.toAdd ∘ π) ∘ idx.symm = (y.toAdd ∘ e.symm) ∘ collapseCol := by
    funext a
    simp [π]
  unfold manyNodeDoubleRows
  dsimp only
  rw [he]
  exact h
#print axioms singleWindowKeep83
end Q484.Height