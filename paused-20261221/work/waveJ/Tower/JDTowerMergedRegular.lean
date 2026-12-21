import JCTowerMergedReceive
import JBTowerSameU
open NumberField
namespace Q484.HeightGrid
open scoped Classical

theorem towerMergedRegularRows {B D S F V A : Type} [Field F] [NumberField F] [Fintype B]
    {G : B → Type} [∀ b, AddCommGroup (G b)]
    {K : (FinitePlace F) → Type} [∀ w, NormedField (K w)]
    (N : ℕ) (r : ℝ) (base P : ∀ b, G b)
    (order : ∀ b, addOrderOf (P b) = N)
    (deleted : B → Finset D) (center : ∀ b, D → G b)
    (H : (FinitePlace F) → ∀ b, AddSubgroup (G b)) (coord : ∀ w b, G b → K w)
    (zero : ∀ w b, ∀ z ∈ H w b, coord w b z = 0 → z = 0)
    (ball : ∀ w b, ∀ z ∈ H w b, ‖coord w b z‖ < ‖(N : K w)‖)
    (expansion : ∀ w b, ∀ z ∈ H w b, N • z = 0 →
      ‖(N : K w) * coord w b z‖ ≤ ‖coord w b z‖ ^ 2)
    (support receivers : Fin (N / ⌈r ^ 60⌉₊) → Finset (FinitePlace F))
    (regular : ∀ g : Fin (N / ⌈r ^ 60⌉₊), (FinitePlace F) → S → B → D →
      Fin (towerBlockLength N ⌈r ^ 60⌉₊ g) → Prop)
    (good : ∀ g, ∀ w ∈ support g, ∀ b, ∀ x ∈ deleted b,
      ∀ i : Fin (towerBlockLength N ⌈r ^ 60⌉₊ g),
        base b + (towerBlockIndex N ⌈r ^ 60⌉₊ ⟨g,i⟩).val • P b - center b x ∉ H w b →
          ∀ u, regular g w u b x i)
    (outside : ∀ g w, w ∉ support g → ∀ i u b, ∀ x ∈ deleted b, regular g w u b x i)
    (receive : ∀ g, ∀ w ∈ support g, w ∈ receivers g → ∀ b, ∀ x ∈ deleted b,
      ∀ i : Fin (towerBlockLength N ⌈r ^ 60⌉₊ g),
        ∃ T u : G b, T ≠ 0 ∧ N • T = 0 ∧ u ∈ H w b ∧
          base b + (towerBlockIndex N ⌈r ^ 60⌉₊ ⟨g,i⟩).val • P b - center b x = T + u) 
    (raw : S → ∀ g, Matrix (Fin (towerBlockLength N ⌈r ^ 60⌉₊ g) × A)
      (Fin (towerBlockLength N ⌈r ^ 60⌉₊ g) × A) (MvPolynomial V F))
    (bound : FinitePlace F → ℝ)
    (estimate : ∀ g (l : FinitePlace F) u i, (∀ b, ∀ x ∈ deleted b, regular g l u b x i) →
      ∀ d k j, l ((raw u g (i,k) (i,j)).coeff d) ≤ (2 : ℝ) ^ bound l) :
    ∃ bad : ∀ g : Fin (N / ⌈r ^ 60⌉₊), FinitePlace F → Finset (Fin (towerBlockLength N ⌈r ^ 60⌉₊ g)),
      (∀ g l, (bad g l).card ≤ ∑ b, (deleted b).card) ∧
      (∀ g l, l ∉ support g → bad g l = ∅) ∧
      (∀ g l, l ∈ receivers g → bad g l = ∅) ∧
      (∀ g (l : FinitePlace F) u d i, i ∉ bad g l → ∀ k j,
        l ((raw u g (i,k) (i,j)).coeff d) ≤ (2 : ℝ) ^ bound l) := by
  obtain ⟨bad, hc, hs, hr, he⟩ := towerMergedReceiveRows N r base P order deleted center H coord
    zero ball expansion support receivers regular good outside receive
  refine ⟨bad, hc, hs, hr, ?_⟩
  intro g l u d i hi k j
  exact estimate g l u i ((he g l i).mp hi u) d k j

#print axioms towerMergedRegularRows
end Q484.HeightGrid
