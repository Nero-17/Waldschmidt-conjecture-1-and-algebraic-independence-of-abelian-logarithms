import Q484.CrystalFull.TransportAvoidKernelAt
namespace Q484.Crystal.NeroFirstCopy

variable {O M K U V W : Type*} [CommRing O] [Field M] [Field K] [Algebra O M]
    [CommRing U] [CommRing V] [CommRing W] {R : Subalgebra O M}

theorem firstDeuringAffineValueN7 (v : R →+* K) (i : R →+* U) (j : U →+* M)
    (inj : Function.Injective j) (gen : ∀ a, j (i a) = a.val)
    (r : U →+* K) (red : ∀ a, r (i a) = v a)
    (x : U) (y : K) (sp : TransportAt v (j x) y) : r x = y := by
  obtain ⟨a,b,hb,hg,hs⟩ := sp
  have h : x * i b = i a := inj (by rw [map_mul,gen,gen,hg])
  have hr := congrArg r h
  rw [map_mul,red,red] at hr
  exact mul_right_cancel₀ hb (hr.trans hs.symm)

theorem firstDeuringAffinePairN7 (v : R →+* K) (i : R →+* U) (j : U →+* M)
    (inj : Function.Injective j) (gen : ∀ a, j (i a) = a.val)
    (g : U →+* V) (h : W →+* V) (readV : V →+* K)
    (red : ∀ a, readV (g (i a)) = v a)
    (t : Fin 2 → U) (w : Fin 2 → W)
    (sp : ∀ l, TransportAt v (j (t l)) (readV (h (w l)))) :
    readV (g (t 0)) = readV (h (w 0)) ∧ readV (g (t 1)) = readV (h (w 1)) :=
  ⟨firstDeuringAffineValueN7 v i j inj gen (readV.comp g) red _ _ (sp 0),
   firstDeuringAffineValueN7 v i j inj gen (readV.comp g) red _ _ (sp 1)⟩

#print axioms firstDeuringAffinePairN7
end Q484.Crystal.NeroFirstCopy
