import Q484.CrystalFull.TransportModelTerm20

namespace Q484.CrystalFull
universe u
set_option maxHeartbeats 1200000

theorem pdModelUnique20 {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] {I : Ideal R} (g : DividedPowers I)
    (j : A →ₐ[R] PDProduct20 g B) (hj : Function.Injective j)
    (range : ∀ z, (∃ a, j a = z) ↔ ∃ t, PDTerm20.value g B t = z)
    (a b : B →ₐ[R] A) (ha : ∀ x, j (a x) = pdModelLeft20 g B x)
    (hb : ∀ x, j (b x) = pdModelRight20 g B x) {J : Ideal A} (d : DividedPowers J)
    (mem : ∀ x, x ∈ J ↔ ∀ m : PDTest20 g B, j x m ∈ m.M)
    (ev : ∀ m : PDTest20 g B, d.IsDPMorphism m.d ((pdModelEval20 g B m).comp j).toRingHom)
    (m : PDTest20 g B) (f : A →ₐ[R] m.S) (hf : d.IsDPMorphism m.d f.toRingHom)
    (fa : f.comp a = m.l) (fb : f.comp b = m.q) :
    f = (pdModelEval20 g B m).comp j := by
  classical
  have rep (t : PDTerm20 B) : ∃ x, j x = PDTerm20.value g B t ∧
      f x = PDTerm20.value g B t m := by
    induction t with
    | left x =>
      rw [PDTerm20.value]
      exact ⟨a x, ha x, DFunLike.congr_fun fa x⟩
    | right x =>
      rw [PDTerm20.value]
      exact ⟨b x, hb x, DFunLike.congr_fun fb x⟩
    | add s t hs ht =>
      obtain ⟨x,hx,fx⟩ := hs
      obtain ⟨y,hy,fy⟩ := ht
      refine ⟨x+y, ?_, ?_⟩
      · rw [map_add,hx,hy,PDTerm20.value]
      · rw [map_add,fx,fy,PDTerm20.value,Pi.add_apply]
    | mul s t hs ht =>
      obtain ⟨x,hx,fx⟩ := hs
      obtain ⟨y,hy,fy⟩ := ht
      refine ⟨x*y, ?_, ?_⟩
      · rw [map_mul,hx,hy,PDTerm20.value]
      · rw [map_mul,fx,fy,PDTerm20.value,Pi.mul_apply]
    | gamma n t ht =>
      obtain ⟨x,hx,fx⟩ := ht
      rw [PDTerm20.value]
      split
      · rename_i h
        have hJ : x ∈ J := (mem x).mpr (by rw [hx]; exact h)
        refine ⟨d.dpow n x, ?_, ?_⟩
        · funext p
          have he : p.d.dpow n (j x p) = j (d.dpow n x) p :=
            (ev p).dpow_comp x hJ
          exact he.symm.trans (by rw [hx])
        · have he : m.d.dpow n (f x) = f (d.dpow n x) := hf.dpow_comp x hJ
          exact he.symm.trans (by rw [fx])
      · exact ⟨0,map_zero j,map_zero f⟩
  ext x
  obtain ⟨t,ht⟩ := (range (j x)).mp ⟨x,rfl⟩
  obtain ⟨y,hy,fy⟩ := rep t
  have hxy : y = x := hj (hy.trans ht)
  change f x = j x m
  rw [← hxy,fy,hy]

#print axioms pdModelUnique20
end Q484.CrystalFull
