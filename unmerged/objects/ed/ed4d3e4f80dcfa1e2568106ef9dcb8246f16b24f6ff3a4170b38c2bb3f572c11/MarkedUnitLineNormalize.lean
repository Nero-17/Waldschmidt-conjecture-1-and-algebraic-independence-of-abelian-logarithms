import Q484.HeightFull.SigmaExtensionDescent

namespace Q484.Height.SigmaExtension
variable {A L G : Type} [AddCommGroup A] [Field L] [AddCommGroup G]
  (E : SigmaExtension A L) (b : A) (inc : Additive Lˣ →+ G) (p : G →+ A)
  (r : G → Additive Lˣ) (ker : p.ker = inc.range)
  (unit : ∀ m, r (inc m) = m)
  (law : ∀ y z, r (y+z) = r y + r z + E.μ (p y) (p z) b)

include ker unit law in
theorem line_normalize (surj : Function.Surjective p) :
    ∃ s : A → G, (∀ a, p (s a) = a) ∧ (∀ a, r (s a) = 0) ∧
      (∀ a y, p y = a → r y = 0 → y = s a) ∧
      ∀ a c, s a + s c - s (a+c) = inc (E.μ a c b) := by
  have bij := E.readPoint_bijective b inc p r surj ker unit law
  choose s hs using fun a : A => bij.2 ⟨a,0⟩
  have hp : ∀ a, p (s a) = a := fun a => congrArg Point.base (hs a)
  have hr : ∀ a, r (s a) = 0 := fun a => congrArg Point.value (hs a)
  refine ⟨s,hp,hr,?_,?_⟩
  · intro a y hy ey
    exact bij.1 ((Point.ext hy ey).trans (hs a).symm)
  · intro a c
    apply sub_eq_iff_eq_add'.mpr
    apply bij.1
    apply Point.ext
    · change p (s a+s c) = p (s (a+c)+inc _)
      rw [map_add,map_add,hp,hp,hp,projection_inc inc p ker,add_zero]
    · change r (s a+s c) = r (s (a+c)+inc _)
      rw [E.line_translate b inc p r ker unit law,law,hp,hp,hr,hr,hr,zero_add]

#print axioms line_normalize
end Q484.Height.SigmaExtension
