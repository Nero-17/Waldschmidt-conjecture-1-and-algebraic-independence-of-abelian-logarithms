import JPackSevenBaseChart
open Q484.Main Q484.Geometry
namespace Q484.PackSeven

theorem n7_generators {B : Type*} [CommRing B] [IsNoetherianRing B]
    (J : Ideal B) :
    ∃ k : ℕ, ∃ q : Fin (k+1) → B, Ideal.span (Set.range q) = J ∧ ∀ i, q i ∈ J := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  have hspan : Ideal.span (↑s : Set B) = J := hs
  let e := (Fintype.equivFin ↥s).symm
  let q : Fin (Fintype.card ↥s + 1) → B := Fin.cons 0 (fun i => (e i).val)
  have hq : ∀ i, q i ∈ J := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [q, Fin.cons_zero] using J.zero_mem
    · simp only [q, Fin.cons_succ]
      rw [← hspan]
      exact Ideal.subset_span (e j).property
  refine ⟨Fintype.card ↥s, q, le_antisymm ?_ ?_, hq⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hq i
  · rw [← hspan]
    apply Ideal.span_le.mpr
    intro b hb
    obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
    apply Ideal.subset_span
    refine ⟨i.succ, ?_⟩
    simp only [q, Fin.cons_succ, hi]

theorem n7_extend_value {X Y : Type*} (r : X → Y → Prop)
    (hu : ∀ x a b, r x a → r x b → a = b)
    (v : ∀ x y, r x y → ℝ) :
    ∃ d : X → ℝ, ∀ x y (h : r x y), d x = v x y h := by
  classical
  refine ⟨fun x => if h : ∃ y, r x y then v x h.choose h.choose_spec else 1, ?_⟩
  intro x y h
  have hex : ∃ z, r x z := ⟨y,h⟩
  simp only [dif_pos hex]
  have he := hu x hex.choose y hex.choose_spec h
  subst y
  rfl

end Q484.PackSeven
