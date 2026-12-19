import Q484.Katz.Entry77GridSmall
namespace Q484.Katz
open Q484.CrystalFull Q484.Height.ComplexFactor Q484.JointCrystal Q484.Scales Filter
open scoped Classical
noncomputable section
variable {d : ℕ} (h : Fin d ≃ Letter Unit) (N : ℕ) [NeZero N]

def entry77GridMask : Finset (Multiplicative (Fin (d+1) → ZMod N)) :=
  (entry77GridSmall h N).map Multiplicative.ofAdd.toEmbedding

theorem entry77GridMask_notMem (x : Multiplicative (Fin (d+1) → ZMod N)) :
    x ∉ entry77GridMask h N ↔ x.toAdd ∉ entry77GridSmall h N := by
  apply not_congr
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    exact ha
  · intro hx
    exact Finset.mem_map.mpr ⟨x.toAdd,hx,rfl⟩

theorem entry77GridMask_card : (entry77GridMask h N).card ≤ 4*N^7 := by
  rw [entry77GridMask,Finset.card_map]
  exact entry77GridSmall_card h N

theorem entry77GridMask_budget {R : ℝ} (hr : 2 ≤ R) (hN : 4 ≤ N)
    (hs : R^62 ≤ (N:ℝ)) {c : ℕ} (hc : (c:ℝ) ≤ R) :
    ((entry77GridMask h N).card:ℝ)*R^62 + (Fintype.card (Multiplicative (Fin (d+1) → ZMod N)):ℝ)*c ≤
      (Fintype.card (Multiplicative (Fin (d+1) → ZMod N)):ℝ)*R^31 := by
  rw [entry77GridMask, Finset.card_map,Fintype.card_congr (Multiplicative.toAdd : Multiplicative (Fin (d+1) → ZMod N) ≃ (Fin (d+1) → ZMod N))]
  exact entry77GridSmall_budget h N hr hN hs hc

theorem entry77GridMask_scale {m D : ℕ → ℕ} (paper : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ j in atTop, ∀ [NeZero (m j ^ k)] {c : ℕ}, (c:ℝ) ≤ smoothR (m j) →
      ((entry77GridMask h (m j ^ k)).card:ℝ)*smoothR (m j)^62 +
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod (m j ^ k))):ℝ)*c ≤
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod (m j ^ k))):ℝ)*smoothR (m j)^31 := by
  filter_upwards [entry77GridSmall_scale h paper hk] with j run
  intro _ c hc
  rw [entry77GridMask,Finset.card_map,Fintype.card_congr (Multiplicative.toAdd : Multiplicative (Fin (d+1) → ZMod (m j^k)) ≃ (Fin (d+1) → ZMod (m j^k)))]
  exact run hc

#print axioms entry77GridMask_budget
#print axioms entry77GridMask_notMem
#print axioms entry77GridMask_scale
end
end Q484.Katz

