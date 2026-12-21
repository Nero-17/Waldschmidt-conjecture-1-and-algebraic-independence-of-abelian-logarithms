import JATGAppHull
import Q484.Perimeter.Insert
import Q484.Perimeter.Integration

namespace Q484.Perimeter
open Q484.Tensor Q484.Spectral

/-- Perimeter computed by replacing a visible chord with the two new sides.
Changing the finite generators of the same convex hull costs nothing. -/
inductive FanPerimeter1513 : Set (ℝ × ℝ) → ℝ → Prop
  | point (a : ℝ × ℝ) : FanPerimeter1513 {a} 0
  | hull {s t : Set (ℝ × ℝ)} {l : ℝ} (prev : FanPerimeter1513 s l)
      (hs : s.Finite) (ns : s.Nonempty) (ht : t.Finite) (nt : t.Nonempty)
      (eq : convexHull ℝ s = convexHull ℝ t) : FanPerimeter1513 t l
  | fan {s : Set (ℝ × ℝ)} {a b x : ℝ × ℝ} {l : ℝ} (prev : FanPerimeter1513 s l)
      (hs : s.Finite) (ha : a ∈ s) (hb : b ∈ s)
      (cross : ∀ y ∈ s, ∃ z, z ∈ segment ℝ x y ∧ z ∈ segment ℝ a b) :
      FanPerimeter1513 (insert x s)
        (l + (cartesianLength a x + cartesianLength b x - cartesianLength a b))

theorem FanPerimeter1513.integral {s : Set (ℝ × ℝ)} {l : ℝ}
    (h : FanPerimeter1513 s l) : l = 2 * δ s := by
  induction h with
  | point a => simp [δ, width]
  | hull _ hs ns ht nt eq ih => exact ih.trans (congrArg (2 * ·) (δ_hull _ _ hs ns ht nt eq))
  | fan _ hs ha hb cross ih => linarith only [ih, chord_increment hs ha hb cross]

theorem Expansion.fanLength1513 {s t : Set (ℝ × ℝ)} (h : Expansion s t) :
    (∃ l, FanPerimeter1513 s l) → ∃ l, FanPerimeter1513 t l := by
  induction h with
  | same hs ns ht nt eq =>
    rintro ⟨l,hl⟩
    exact ⟨l,.hull hl hs ns ht nt eq⟩
  | fan hs ha hb cross =>
    rintro ⟨l,hl⟩
    exact ⟨_,.fan hl hs ha hb cross⟩
  | trans _ _ ih jk => exact fun h => jk (ih h)

theorem fanPrice1513 {X : Type} (price : Set X → ℝ) (f : ℝ × ℝ → X)
    (hper : ∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V)
    (V : Set (ℝ × ℝ)) (hv : V.Finite) (hn : V.Nonempty) :
    ∃! l, FanPerimeter1513 V l ∧ price (f '' V) = l / 2 := by
  obtain ⟨a,ha⟩ := hn
  have h : Expansion {a} V := expansion_of_hull (fun hs ns => expand_insert hs ns)
    (Set.finite_singleton _) (Set.singleton_nonempty _) hv ⟨a,ha⟩
    (Set.singleton_subset_iff.mpr (subset_convexHull ℝ V ha))
  obtain ⟨l,hl⟩ := h.fanLength1513 ⟨0,.point a⟩
  refine ⟨l, ⟨hl, ?_⟩, fun y hy => hy.1.integral.trans hl.integral.symm⟩
  rw [hper V hv ⟨a,ha⟩, hl.integral]
  ring

end Q484.Perimeter
