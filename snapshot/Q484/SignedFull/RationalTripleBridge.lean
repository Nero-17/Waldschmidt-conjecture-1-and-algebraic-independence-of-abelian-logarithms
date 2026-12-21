import Q484.SignedFull.RationalTripleFrob
namespace Q484.Signed

theorem rational_frobenius_extend {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (embed : V →ₗ[K] U) (hinj : Function.Injective embed)
    (pull : W →ₗ[K] V) (F : Module.End K V) (G : Module.End K W)
    (comm : ∀ z, F (pull z) = pull (G z))
    (x y : V) (x' y' : W) (w t w' t' : U)
    (hw : embed x = w) (ht : embed y = t)
    (hw' : embed (pull x') = w') (ht' : embed (pull y') = t')
    {A B C D Ai Bi Ci Di : K}
    (fx : F x = Ai • x + Bi • y) (fy : F y = Ci • x + Di • y)
    (gx : G x' = A • x' + B • y') (gy : G y' = C • x' + D • y') :
    ∃ Φ : Module.End K U, Φ w = Ai • w + Bi • t ∧ Φ t = Ci • w + Di • t ∧
      Φ w' = A • w' + B • t' ∧ Φ t' = C • w' + D • t' := by
  obtain ⟨s,hs⟩ := embed.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let Φ := embed.comp (F.comp s)
  have h (v : V) : Φ (embed v) = embed (F v) := by
    have e : s (embed v) = v := LinearMap.congr_fun hs v
    simp only [Φ, LinearMap.comp_apply, e]
  subst w t w' t'
  refine ⟨Φ,?_,?_,?_,?_⟩
  · rw [h,fx,map_add,map_smul,map_smul]
  · rw [h,fy,map_add,map_smul,map_smul]
  · simp only [h,comm,gx,map_add,map_smul]
  · simp only [h,comm,gy,map_add,map_smul]

end Q484.Signed
