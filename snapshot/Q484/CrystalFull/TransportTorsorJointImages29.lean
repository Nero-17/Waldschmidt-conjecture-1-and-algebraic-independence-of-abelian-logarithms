import Q484.CrystalFull.TransportTorsorJointFour25
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
set_option maxHeartbeats 3500000

universe u
theorem firstJointImages29 {k : Type*} {κ : Type u} {A : Type*} [Field k] [Field κ] [Algebra k κ] [CommRing A]
    (Y Z : WeierstrassCurve.Affine κ)
    (b : pdInfinityRing Y) (e d : Y.CoordinateRing)
    (b' : pdInfinityRing Z) (e' d' : Z.CoordinateRing)
    (v : Fin 4 → MvPolynomial (Fin 2) k)
    (h : firstFourEval25 Y b e d (fun i => map (algebraMap k κ) (v i)))
    (h' : firstFourEval25 Z b' e' d' (fun i => map (algebraMap k κ) (v i)))
    (f : Y.CoordinateRing →+* A) (g : Z.CoordinateRing →+* A)
    (s : pdInfinityRing Y →+* A) (t : pdInfinityRing Z →+* A)
    (hc : ∀ a : k, f (algebraMap κ _ (algebraMap k κ a)) =
      g (algebraMap κ _ (algebraMap k κ a)))
    (hi : ∀ a : k, s (algebraMap κ _ (algebraMap k κ a)) =
      t (algebraMap κ _ (algebraMap k κ a)))
    (hx : f (traceFrobX Y) = g (traceFrobX Z)) (hy : f (traceFrobY Y) = g (traceFrobY Z))
    (ht : s (traceFrobT Y) = t (traceFrobT Z)) (hz : s (traceFrobZ Y) = t (traceFrobZ Z)) :
    s b = t b' ∧ f (traceFrobY Y * e) = g (traceFrobY Z * e') ∧ f d = g d' := by
  have aux {B C : Type u} [CommRing B] [CommRing C] [Algebra κ B] [Algebra κ C]
      (F : B →+* A) (G : C →+* A) (u : Fin 2 → B) (w : Fin 2 → C)
      (ha : ∀ a : k, F (algebraMap κ B (algebraMap k κ a)) =
        G (algebraMap κ C (algebraMap k κ a)))
      (hw : ∀ i, F (u i) = G (w i)) (p : MvPolynomial (Fin 2) k) :
      F (eval₂ (algebraMap κ B) u (map (algebraMap k κ) p)) =
        G (eval₂ (algebraMap κ C) w (map (algebraMap k κ) p)) := by
    rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_map]
    induction p using MvPolynomial.induction_on with
    | C a => simpa only [eval₂_C, RingHom.comp_apply] using ha a
    | add p q hp hq => rw [eval₂_add,eval₂_add,map_add,map_add,hp,hq]
    | mul_X p i hp => rw [eval₂_mul,eval₂_mul,eval₂_X,eval₂_X,map_mul,map_mul,hp,hw]
  have aff := aux f g ![traceFrobX Y,traceFrobY Y] ![traceFrobX Z,traceFrobY Z] hc
    (by intro i; fin_cases i; exact hx; exact hy)
  have inf := aux s t ![traceFrobT Y,traceFrobZ Y] ![traceFrobT Z,traceFrobZ Z] hi
    (by intro i; fin_cases i; exact ht; exact hz)
  refine ⟨?_,?_,?_⟩
  · rw [← h.2.1, ← h'.2.1]; exact inf (v 1)
  · rw [← h.2.2.1, ← h'.2.2.1]; exact aff (v 2)
  · rw [← h.2.2.2, ← h'.2.2.2]; exact aff (v 3)

#print axioms firstJointImages29
end Q484.Crystal.NeroFirstCopy
