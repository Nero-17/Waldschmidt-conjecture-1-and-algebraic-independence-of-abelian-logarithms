import JVShiftKernel
import JVShiftBudget

namespace JTShiftGeom
variable {X Y Z : Type*} [Fintype X] [Fintype Z] [DecidableEq Y]

theorem two_shift_counts (e₁ e₂ : X ≃ Y × Z) (b₁ b₂ : Finset Y) :
    (Finset.univ.filter fun x => (e₁ x).1 ∈ b₁).card =
      b₁.card * Fintype.card Z ∧
    (Finset.univ.filter fun x => (e₂ x).1 ∈ b₂).card =
      b₂.card * Fintype.card Z :=
  ⟨fiber_card e₁ b₁, fiber_card e₂ b₂⟩

theorem two_shift_union [DecidableEq X]
    (e₁ e₂ : X ≃ Y × Z) (b₁ b₂ : Finset Y) :
    ((Finset.univ.filter fun x => (e₁ x).1 ∈ b₁) ∪
      (Finset.univ.filter fun x => (e₂ x).1 ∈ b₂)).card ≤
      (b₁.card + b₂.card) * Fintype.card Z := by
  have h := Finset.card_union_le
    (Finset.univ.filter fun x => (e₁ x).1 ∈ b₁)
    (Finset.univ.filter fun x => (e₂ x).1 ∈ b₂)
  rw [fiber_card, fiber_card, ← Nat.add_mul] at h
  exact h

theorem two_shift_good (e₁ e₂ : X ≃ Y × Z) (b₁ b₂ : Finset Y)
    (h : (b₁.card + b₂.card) * Fintype.card Z < Fintype.card X) :
    ∃ x : X, (e₁ x).1 ∉ b₁ ∧ (e₂ x).1 ∉ b₂ := by
  classical
  by_contra hn
  have hs : (Finset.univ : Finset X) ⊆
      (Finset.univ.filter fun x => (e₁ x).1 ∈ b₁) ∪
      (Finset.univ.filter fun x => (e₂ x).1 ∈ b₂) := by
    intro x hx
    apply Finset.mem_union.mpr
    by_cases h₁ : (e₁ x).1 ∈ b₁
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h₁⟩)
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨hx, Classical.byContradiction fun h₂ => hn ⟨x, h₁, h₂⟩⟩)
  have hc := (Finset.card_le_card hs).trans (two_shift_union e₁ e₂ b₁ b₂)
  rw [Finset.card_univ] at hc
  exact (Nat.not_le_of_gt h) hc
end JTShiftGeom

namespace Q484.JTShiftDispatch

theorem dispatchBoth {Row A B : Type*} [DecidableEq Row]
    {draws : ℕ} (x : Fin draws → Row) (hx : Function.Injective x)
    (badA : A → Finset Row) (badB : B → Finset Row)
    (limitA : A → ℕ) (limitB : B → ℕ)
    (ha : ∀ a, (Finset.univ.filter (fun i => x i ∈ badA a)).card ≤ limitA a)
    (hb : ∀ b, (Finset.univ.filter (fun i => x i ∈ badB b)).card ≤ limitB b) :
    let rows := Finset.univ.map (⟨x, hx⟩ : Fin draws ↪ Row)
    rows.card = draws ∧
    (∀ a, (rows ∩ badA a).card ≤ limitA a) ∧
    (∀ b, (rows ∩ badB b).card ≤ limitB b) ∧
    (∀ a, draws - limitA a ≤ (rows \ badA a).card) ∧
    (∀ b, draws - limitB b ≤ (rows \ badB b).card) := by
  intro rows
  have size : rows.card = draws := by simp [rows]
  have boundA : ∀ a, (rows ∩ badA a).card ≤ limitA a :=
    (Q484.JVShiftBudget.dispatchTests x hx badA limitA).2.mp ha
  have boundB : ∀ b, (rows ∩ badB b).card ≤ limitB b :=
    (Q484.JVShiftBudget.dispatchTests x hx badB limitB).2.mp hb
  have good (s : Finset Row) (n : ℕ) (h : (rows ∩ s).card ≤ n) :
      draws - n ≤ (rows \ s).card := by
    have parts := Finset.card_sdiff_add_card_inter rows s
    omega
  exact ⟨size, boundA, boundB,
    fun a => good _ _ (boundA a), fun b => good _ _ (boundB b)⟩

theorem paired_good_rows {α ι κ : Type*} {L c g : ℕ}
    (x : Fin L → α) (finiteBad : ι → Finset α)
    (infiniteBad : κ → Finset α) [DecidableEq α]
    (hf : ∀ i, (Finset.univ.filter (fun k => x k ∈ finiteBad i)).card < c)
    (hi : ∀ j, (Finset.univ.filter (fun k => x k ∈ infiniteBad j)).card < c)
    (i : ι) (j : κ) :
    let good := Finset.univ.filter
      (fun k => x k ∉ finiteBad i ∧ x k ∉ infiniteBad j)
    L - 2 * (c - 1) ≤ good.card ∧
      (g + 2 * (c - 1) < L →
        Nonempty (Fin (g + 1) ↪ ↥good)) := by
  intro good
  let a := Finset.univ.filter (fun k => x k ∈ finiteBad i)
  let b := Finset.univ.filter (fun k => x k ∈ infiniteBad j)
  have ha : a.card < c := hf i
  have hb : b.card < c := hi j
  have hu : (a ∪ b).card ≤ a.card + b.card :=
    Finset.card_union_le a b
  have he : good = Finset.univ \ (a ∪ b) := by
    ext k
    simp [good, a, b, not_or]
  have hp := Finset.card_sdiff_add_card_inter
    (Finset.univ : Finset (Fin L)) (a ∪ b)
  rw [← he, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hp
  refine ⟨by omega, ?_⟩
  intro hg
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, Fintype.card_coe]
  omega

theorem paired_good_values {α ι κ : Type*} [DecidableEq α] {L c g : ℕ}
    (x : Fin L → α) (hx : Function.Injective x)
    (finiteBad : ι → Finset α) (infiniteBad : κ → Finset α)
    (hf : ∀ i, (Finset.univ.filter (fun k => x k ∈ finiteBad i)).card < c)
    (hi : ∀ j, (Finset.univ.filter (fun k => x k ∈ infiniteBad j)).card < c)
    (hg : g + 2 * (c - 1) < L) (i : ι) (j : κ) :
    ∃ y : Fin (g + 1) ↪ α, ∀ k, y k ∈ Set.range x ∧
      y k ∉ finiteBad i ∧ y k ∉ infiniteBad j := by
  obtain ⟨e⟩ := (paired_good_rows (g := g) x finiteBad infiniteBad hf hi i j).2 hg
  refine ⟨⟨fun k => x (e k).val, ?_⟩, ?_⟩
  · intro k l h
    exact e.injective (Subtype.ext (hx h))
  · intro k
    exact ⟨⟨(e k).val, rfl⟩, (Finset.mem_filter.mp (e k).property).2⟩

end Q484.JTShiftDispatch
