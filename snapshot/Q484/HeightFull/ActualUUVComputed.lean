import Q484.HeightFull.ActualUUVInverse

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem actualUUVComputed {T S X D : Scheme.{0}} {U V : S.Opens}
    {π : X ⟶ S} {F G : D ⟶ X} {L : D.Opens}
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (c : Correction U V π F G L) (a : T ⟶ L.toScheme)
    (q : L.toScheme ⟶ V.toScheme) (m : D ⟶ X)
    (z : Γ(L.toScheme,⊤)) (hz : Computes i j c z)
    (hm : L.ι ≫ m = homOfVector q (fun _ : Unit => z) ≫ j)
    (f g : T ⟶ U.toScheme) (u v : Γ(T,⊤))
    (hf : restrictInput U V a c.first = .inl f)
    (hg : restrictInput U V a c.secondInput = .inl g)
    (hu : homOfVector f (fun _ : Unit => u) ≫ i = a ≫ L.ι ≫ F)
    (hv : homOfVector g (fun _ : Unit => v) ≫ i = a ≫ L.ι ≫ G)
    (zero : a.appTop c.value = 0) :
    a ≫ L.ι ≫ m = homOfVector (a ≫ q) (fun _ : Unit => u + v) ≫ j := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hz
  have ex := represented_pre U V i j a c.first x
  have ey := represented_pre U V i j a c.secondInput y
  rw [hf,hx,← hu] at ex
  rw [hg,hy,← hv] at ey
  have eqx : a.appTop x = u := coord_eq U i π hi f ex
  have eqy : a.appTop y = v := coord_eq U i π hi g ey
  rw [hm,← Category.assoc,pullCoord,map_add,map_add,eqx,eqy,zero,add_zero]

#print axioms actualUUVComputed
end Q484.HeightFull.ActualVectorAtlas
