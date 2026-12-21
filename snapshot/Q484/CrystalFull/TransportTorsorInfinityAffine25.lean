import Q484.CrystalFull.TransportTorsorInfinityRead25
import Q484.CrystalFull.TransportTorsorAffineRead25

namespace Q484.CrystalFull
universe u

theorem torsorInfinityAffine25 {U W V L : Type u} [CommRing U] [CommRing W]
    [CommRing V] [Field L] (g : U →+* V) (j : W →+* V)
    (r : V →+* L) (inj : Function.Injective r)
    (t : Fin 2 → U) (w : Fin 2 → W) (x y x' y' : L)
    (hx : x = x') (hy : y = y') (hne : y ≠ 0)
    (ht : r (g (t 0)) * y = x) (hz : r (g (t 1)) * y = 1)
    (ht' : r (j (w 0)) * y' = x') (hz' : r (j (w 1)) * y' = 1) :
    ∀ i, g (t i) = j (w i) := by
  subst x' y'
  exact torsorReadInjective25 g j r inj t w
    (mul_right_cancel₀ hne (ht.trans ht'.symm))
    (mul_right_cancel₀ hne (hz.trans hz'.symm))
#print axioms torsorInfinityAffine25

theorem torsorBothRead25 {A B C U W V L : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing U] [CommRing W]
    [CommRing V] [Field L]
    (a : A →+* C) (b : B →+* C) (s : C →+* L) (hs : Function.Injective s)
    (g : U →+* V) (j : W →+* V) (r : V →+* L) (hr : Function.Injective r)
    (p : Fin 2 → A) (q : Fin 2 → B) (t : Fin 2 → U) (w : Fin 2 → W)
    (hx : s (a (p 0)) = s (b (q 0))) (hy : s (a (p 1)) = s (b (q 1)))
    (hne : s (a (p 1)) ≠ 0)
    (ht : r (g (t 0)) * s (a (p 1)) = s (a (p 0)))
    (hz : r (g (t 1)) * s (a (p 1)) = 1)
    (ht' : r (j (w 0)) * s (b (q 1)) = s (b (q 0)))
    (hz' : r (j (w 1)) * s (b (q 1)) = 1) :
    (∀ i, a (p i) = b (q i)) ∧ (∀ i, g (t i) = j (w i)) :=
  ⟨torsorReadInjective25 a b s hs p q hx hy,
   torsorInfinityAffine25 g j r hr t w _ _ _ _ hx hy hne ht hz ht' hz'⟩
#print axioms torsorBothRead25
end Q484.CrystalFull
