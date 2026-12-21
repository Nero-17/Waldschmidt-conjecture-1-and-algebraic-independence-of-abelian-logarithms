import JKFullFiber

namespace Q484.JointCrystal

theorem cm_middle_injective
    {A E B A' E' B' : Type*}
    [AddCommGroup A] [AddCommGroup E] [AddCommGroup B]
    [AddCommGroup A'] [AddCommGroup E'] [AddCommGroup B']
    (i : A →+ E) (p : E →+ B) (i' : A' →+ E') (p' : E' →+ B')
    (a : A →+ A') (j : E →+ E') (b : B →+ B')
    (lift : ∀ x, p x = 0 → ∃ y, i y = x)
    (inc : Function.Injective i') (ha : Function.Injective a)
    (hb : Function.Injective b)
    (left : ∀ y, j (i y) = i' (a y))
    (right : ∀ x, p' (j x) = b (p x)) :
    Function.Injective j := by
  intro x y h
  have hz : j (x - y) = 0 := by rw [map_sub, h, sub_self]
  have hp : p (x - y) = 0 := by
    apply hb
    rw [← right, hz, map_zero, map_zero]
  obtain ⟨z, he⟩ := lift _ hp
  have hzero : z = 0 := by
    apply ha
    apply inc
    rw [← left, he, hz, map_zero, map_zero]
  exact sub_eq_zero.mp (he.symm.trans (by rw [hzero, map_zero]))

theorem full_division_fiber_of_layer_embeddings (F : Type*) [Field F] [CharZero F]
    {E V G K B S T : Type*} [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup E] [AddCommGroup K] [AddCommGroup B] [Finite S] [Finite T]
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) (ι : K →+ G) (π : G →+ B)
    (inj : Function.Injective ι)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k : K, ι k = g)
    (s : localTorsion n B →+ G) (split : ∀ b, π (s b) = b.val)
    (kernelLabel : {x : K // n • x = 0} ≃ S)
    (baseLabel : {x : B // n • x = 0} ≃ T)
    {D U A : Type*} [AddCommGroup D] [AddCommGroup U] [AddCommGroup A]
    (r : E →+ D) (i : U →+ D) (q : D →+ A)
    (lift : ∀ d, q d = 0 → ∃ u, i u = d)
    (j : E →+ V) (d : D →+ G) (u : U →+ K) (a : A →+ B)
    (v : r.ker →+ p.ker)
    (hv : Function.Injective v) (hu : Function.Injective u) (ha : Function.Injective a)
    (vector : ∀ z : r.ker, j z.val = (v z).val)
    (quotient : ∀ z, p (j z) = d (r z))
    (torus : ∀ z, d (i z) = ι (u z))
    (base : ∀ z, π (d z) = a (q z))
    (algebraicLabel : {x : E // n • x = 0} ≃ S × T)
    (div : Function.Surjective (fun x : E => n • x))
    (x : E) (y : V) (hy : n • y = j x) :
    ∃! z : E, n • z = x ∧ j z = y := by
  have hd := cm_middle_injective i q ι π u d a lift inj hu ha torus base
  have hj := cm_middle_injective r.ker.subtype r p.ker.subtype p v j d
    (fun z hz => ⟨⟨z, hz⟩, rfl⟩) (fun _ _ h => Subtype.ext h) hv hd vector quotient
  exact full_division_fiber F p onto n hn ι π inj exactness s split kernelLabel
    baseLabel j hj algebraicLabel div x y hy

end Q484.JointCrystal
