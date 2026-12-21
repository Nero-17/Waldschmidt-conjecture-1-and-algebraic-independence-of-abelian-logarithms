import JEnd48UnitImages

namespace Q484.End48

section
variable {G R F U : Type*} [CommGroup G] [CommRing R] [Field F]
    [Fintype F] [Module (ZMod 2) F] [AddCommGroup U] [Module (ZMod 2) U]

/-- The coefficient of 2 in the 31st power, on any presentation of
the unit square classes. The two reduction laws express ker(red) = 2R
and Ann(2) = ker(red) in the ring modulo four. -/
theorem unit_delta_exists
    (m : G →* R) (red : R →+* F) (card : Fintype.card F = 32)
    (ker : ∀ x, red x = 0 ↔ (2 : R) ∣ x)
    (ann : ∀ x, (2 : R) * x = 0 ↔ red x = 0)
    (c : G →* Multiplicative U) (onto : Function.Surjective c)
    (sq : ∀ x, c x = 1 → IsSquare x) :
    ∃ δ : U →ₗ[ZMod 2] F,
      (∀ x t, m x ^ 31 = 1 + 2 * t → δ (c x).toAdd = red t) ∧
      (∀ x, δ (c x).toAdd = 0 ↔ m x ^ 31 = 1) := by
  classical
  have lift : ∀ x, ∃ t, m x ^ 31 = 1 + 2 * t := by
    intro x
    have hn : red (m x) ≠ 0 := by
      exact (((Group.isUnit x).map m).map red).ne_zero
    have hp := FiniteField.pow_card_sub_one_eq_one (red (m x)) hn
    rw [card] at hp
    have h : red (m x ^ 31 - 1) = 0 := by
      rw [map_sub, map_one, map_pow, show red (m x) ^ 31 = 1 from hp, sub_self]
    obtain ⟨t, ht⟩ := (ker _).mp h
    exact ⟨t, by rw [add_comm, ← ht, sub_add_cancel]⟩
  choose t ht using lift
  have unique : ∀ x a, m x ^ 31 = 1 + 2 * a → red (t x) = red a := by
    intro x a ha
    apply sub_eq_zero.mp
    rw [← map_sub, ← ann, mul_sub]
    exact sub_eq_zero.mpr (add_left_cancel ((ht x).symm.trans ha))
  have two : red 2 = 0 := (ker _).mpr dvd_rfl
  have add : ∀ x y, red (t (x * y)) = red (t x) + red (t y) := by
    intro x y
    have h : m (x * y) ^ 31 = 1 + 2 * (t x + t y + 2 * t x * t y) := by
      rw [map_mul, mul_pow, ht x, ht y]
      ring
    rw [unique _ _ h, map_add, map_add, map_mul, map_mul, two, zero_mul, zero_mul, add_zero]
  have zero : ∀ x, c x = 1 → red (t x) = 0 := by
    intro x hx
    obtain ⟨y, hy⟩ := sq x hx
    have h2 : (2 : F) = 0 := by
      rw [show (2 : F) = 1 + 1 by ring, ← map_one red, ← map_add,
        show (1 : R) + 1 = 2 by ring, two]
    rw [hy, add, ← two_mul, h2, zero_mul]
  have same : ∀ x y, c x = c y → red (t x) = red (t y) := by
    intro x y h
    have hz := zero (x / y) (by rw [map_div, h, div_eq_mul_inv, mul_inv_cancel])
    have he := add (x / y) y
    rwa [div_mul_cancel, hz, zero_add] at he
  choose rep hrep using onto
  let f : U → F := fun u => red (t (rep (Multiplicative.ofAdd u)))
  have value : ∀ x, f (c x).toAdd = red (t x) := by
    intro x
    exact same _ _ (hrep (c x))
  have plus : ∀ u v, f (u + v) = f u + f v := by
    intro u v
    let x := rep (Multiplicative.ofAdd u)
    let y := rep (Multiplicative.ofAdd v)
    have h : c (x * y) = Multiplicative.ofAdd (u + v) := by
      rw [map_mul, show c x = _ from hrep (Multiplicative.ofAdd u),
        show c y = _ from hrep (Multiplicative.ofAdd v)] <;> rfl
    have he := value (x * y)
    rw [h, add] at he
    exact he
  have fzero : f 0 = 0 := by
    have h := plus 0 0
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero (f 0)).trans h)).symm
  let δ : U →ₗ[ZMod 2] F :=
    { toFun := f
      map_add' := plus
      map_smul' := by
        intro a u
        have h : a = 0 ∨ a = 1 := by
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases h with rfl | rfl <;> simp [fzero] }
  refine ⟨δ, ?_, ?_⟩
  · intro x a ha
    exact (value x).trans (unique x a ha)
  · intro x
    change f (c x).toAdd = 0 ↔ _
    rw [value, ← ann, ht x, add_eq_left]

theorem quintic_actual_unit_images
    (m : G →* R) (red : R →+* F) (card : Fintype.card F = 32)
    (ker : ∀ x, red x = 0 ↔ (2 : R) ∣ x)
    (ann : ∀ x, (2 : R) * x = 0 ↔ red x = 0)
    (c : G →* Multiplicative U) (onto : Function.Surjective c)
    (sq : ∀ x, c x = 1 → IsSquare x)
    (a b : G) (hb : m b = m a - 1) (hθ : m a ^ 5 = m a ^ 3 + 1)
    (basis : LinearIndependent (ZMod 2) (fun i : Fin 5 => red (m a) ^ i.val)) :
    LinearIndependent (ZMod 2) ![(c a).toAdd, (c b).toAdd] := by
  obtain ⟨δ, hδ, _⟩ := unit_delta_exists m red card ker ann c onto sq
  have h4 : (4 : R) = 0 := by
    rw [show (4 : R) = 2 * 2 by ring, ann, ker]
  refine quintic_unit_images (m a) h4 hθ red basis δ (c a).toAdd (c b).toAdd (hδ a) ?_
  intro t ht
  exact hδ b t (by rw [hb, ht])

end

#print axioms unit_delta_exists
#print axioms quintic_actual_unit_images
end Q484.End48
