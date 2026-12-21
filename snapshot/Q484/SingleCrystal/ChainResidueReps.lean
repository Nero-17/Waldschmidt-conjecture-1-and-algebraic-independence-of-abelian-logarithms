import Q484.SingleCrystal.ChainResidueCoord

namespace Q484.Height.FW

private theorem residueShift (U : Finset ℂ) (f : ℂ → ℝ) :
    ∃ a : ℝ, ∀ x ∈ U, ∀ n : ℤ, f x + n ≠ a ∧ f x + n ≠ a + 1 := by
  let values := fun p : ↥U × ℤ => f p.1.val + p.2
  have h : ∃ a : ℝ, a ∉ Set.range values := by
    by_contra! hall
    apply Set.not_countable_univ (α := ℝ)
    exact (Set.countable_range values).mono fun a _ => hall a
  obtain ⟨a,ha⟩ := h
  refine ⟨a,fun x hx n => ⟨fun e => ha ⟨(⟨x,hx⟩,n),e⟩,?_⟩⟩
  intro e
  apply ha
  refine ⟨(⟨x,hx⟩,n-1),?_⟩
  change f x + ((n-1 : ℤ) : ℝ) = a
  rw [Int.cast_sub,Int.cast_one]
  linarith

private theorem residueShiftUnique (x a : ℝ) (h : ∀ n : ℤ, x + n ≠ a) :
    ∃! n : ℤ, x + n ∈ Set.Ioo a (a+1) := by
  refine ⟨-⌊x-a⌋,?_,?_⟩
  · have hl := Int.floor_le (x-a)
    have hu := Int.lt_floor_add_one (x-a)
    refine ⟨lt_of_le_of_ne ?_ (Ne.symm (h _)),?_⟩ <;> rw [Int.cast_neg] <;> linarith
  · rintro n ⟨hl,hu⟩
    have e : ⌊x-a⌋ = -n := by
      apply Int.floor_eq_iff.mpr
      rw [Int.cast_neg]
      constructor <;> linarith
    rw [e,neg_neg]

theorem chainResidueReps (P : Periods) (U : Finset ℂ) :
    ∃ a b : ℝ,
      (∀ x ∈ U, ∃! k : ℤ × ℤ,
        (residueCoord P (x + period P k)).1 ∈ Set.Ioo a (a+1) ∧
        (residueCoord P (x + period P k)).2 ∈ Set.Ioo b (b+1)) ∧
      (∀ x ∈ U, ∀ k : ℤ × ℤ,
        (residueCoord P (x + period P k)).1 ≠ a ∧
        (residueCoord P (x + period P k)).1 ≠ a+1 ∧
        (residueCoord P (x + period P k)).2 ≠ b ∧
        (residueCoord P (x + period P k)).2 ≠ b+1) := by
  obtain ⟨a,ha⟩ := residueShift U (fun z => (residueCoord P z).1)
  obtain ⟨b,hb⟩ := residueShift U (fun z => (residueCoord P z).2)
  refine ⟨a,b,?_,?_⟩
  · intro x hx
    obtain ⟨m,hm,um⟩ := residueShiftUnique (residueCoord P x).1 a (fun n => (ha x hx n).1)
    obtain ⟨n,hn,un⟩ := residueShiftUnique (residueCoord P x).2 b (fun n => (hb x hx n).1)
    simp only [residueCoord_add_period,Prod.fst_add,Prod.snd_add]
    exact ⟨(m,n),⟨hm,hn⟩,fun k hk => Prod.ext (um k.1 hk.1) (un k.2 hk.2)⟩
  · intro x hx k
    rw [residueCoord_add_period]
    exact ⟨(ha x hx k.1).1,(ha x hx k.1).2,hb x hx k.2⟩

#print axioms chainResidueReps
end Q484.Height.FW
