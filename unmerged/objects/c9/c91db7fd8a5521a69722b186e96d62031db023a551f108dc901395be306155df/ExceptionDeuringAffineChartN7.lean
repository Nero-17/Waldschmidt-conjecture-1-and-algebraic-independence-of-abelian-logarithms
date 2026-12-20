import Q484.Crystal.ExceptionDeuringAffinePairN7
namespace Q484.Crystal.NeroFirstCopy

theorem firstDeuringAffineChartN7 {O M K A U V W : Type*}
    [CommRing O] [Field M] [Field K] [Algebra O M]
    [CommRing A] [Algebra O A] [CommRing U] [CommRing V] [CommRing W]
    (i : A →ₐ[O] M) (R : Subalgebra O M) (ri : i.range = R)
    (v : R →+* K) (u : A →+* U) (j : U →+* M)
    (inj : Function.Injective j) (gen : ∀ a, j (u a) = i a)
    (g : U →+* V) (h : W →+* V) (readV : V →+* K)
    (red : ∀ a (b : R), i a = b.val → readV (g (u a)) = v b)
    (t : Fin 2 → U) (w : Fin 2 → W)
    (sp : ∀ l, TransportAt v (j (t l)) (readV (h (w l)))) :
    readV (g (t 0)) = readV (h (w 0)) ∧ readV (g (t 1)) = readV (h (w 1)) := by
  have lift (b : R) : ∃ a, i a = b.val := by
    change b.val ∈ i.range
    rw [ri]
    exact b.property
  have coord (l : Fin 2) : readV (g (t l)) = readV (h (w l)) := by
    obtain ⟨a,b,hb,hg,hs⟩ := sp l
    obtain ⟨a',ha'⟩ := lift a
    obtain ⟨b',hb'⟩ := lift b
    have e : t l * u b' = u a' := inj (by rw [map_mul,gen,gen,hb',ha',hg])
    have hr : readV (g (t l * u b')) = readV (g (u a')) := congrArg (fun x => readV (g x)) e

    rw [map_mul,map_mul,red b' b hb',red a' a ha'] at hr
    exact mul_right_cancel₀ hb (hr.trans hs.symm)
  exact ⟨coord 0,coord 1⟩

#print axioms firstDeuringAffineChartN7
end Q484.Crystal.NeroFirstCopy

