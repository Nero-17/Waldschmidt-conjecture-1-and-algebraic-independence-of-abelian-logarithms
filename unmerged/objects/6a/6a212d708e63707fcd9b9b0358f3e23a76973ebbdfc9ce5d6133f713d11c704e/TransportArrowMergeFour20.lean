import Q484.Crystal.CechLocal
namespace Q484.Crystal
universe u
set_option maxHeartbeats 1200000
theorem arrowMergeFour20
    {A B C T B₀ B₁ B₂ C₀ C₁ C₂ T₀ T₁ : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    [CommRing B₀] [CommRing B₁] [CommRing B₂]
    [CommRing C₀] [CommRing C₁] [CommRing C₂] [CommRing T₀] [CommRing T₁]
    [Algebra A B] [Algebra A C] [Algebra A T]
    [Algebra B B₀] [Algebra B B₁] [Algebra B B₂]
    [Algebra C C₀] [Algebra C C₁] [Algebra C C₂]
    [Algebra T T₀] [Algebra T T₁]
    (a b : A) (hab : IsCoprime a b)
    [IsLocalization.Away a B] [IsLocalization.Away b C] [IsLocalization.Away (a*b) T]
    (l : B →ₐ[A] T) (r : C →ₐ[A] T)
    (c d : B) (hcd : IsCoprime c d)
    [IsLocalization.Away c B₀] [IsLocalization.Away d B₁] [IsLocalization.Away (c*d) B₂]
    (i : B₀ →ₐ[B] B₂) (j : B₁ →ₐ[B] B₂)
    (e f : C) (hef : IsCoprime e f)
    [IsLocalization.Away e C₀] [IsLocalization.Away f C₁] [IsLocalization.Away (e*f) C₂]
    (k : C₀ →ₐ[C] C₂) (m : C₁ →ₐ[C] C₂)
    (g h : T) (hgh : IsCoprime g h)
    [IsLocalization.Away g T₀] [IsLocalization.Away h T₁]
    (p : B₀ →+* T₀) (q : B₁ →+* T₁) (s : C₀ →+* T₀) (t : C₁ →+* T₁)
    (hp : ∀ x, algebraMap T T₀ (l x) = p (algebraMap B B₀ x))
    (hq : ∀ x, algebraMap T T₁ (l x) = q (algebraMap B B₁ x))
    (hs : ∀ y, algebraMap T T₀ (r y) = s (algebraMap C C₀ y))
    (ht : ∀ y, algebraMap T T₁ (r y) = t (algebraMap C C₁ y))
    (x : B₀) (y : B₁) (z : C₀) (w : C₁)
    (hxy : i x = j y) (hzw : k z = m w) (hxz : p x = s z) (hyw : q y = t w) :
    ∃! u : A, algebraMap B B₀ (algebraMap A B u) = x ∧
      algebraMap B B₁ (algebraMap A B u) = y ∧
      algebraMap C C₀ (algebraMap A C u) = z ∧
      algebraMap C C₁ (algebraMap A C u) = w := by
  obtain ⟨v,⟨vx,vy⟩,uv⟩ := cech_glue c d hcd i j x y hxy
  obtain ⟨v',⟨vz,vw⟩,uv'⟩ := cech_glue e f hef k m z w hzw
  have hv : l v = r v' := cech_injective g h hgh (A:=T₀) (B:=T₁)
    (by rw [hp,hs,vx,vz,hxz]) (by rw [hq,ht,vy,vw,hyw])
  obtain ⟨u,⟨hu,hu'⟩,uniq⟩ := cech_glue a b hab l r v v' hv
  refine ⟨u,⟨(congrArg (algebraMap B B₀) hu).trans vx, (congrArg (algebraMap B B₁) hu).trans vy,
    (congrArg (algebraMap C C₀) hu').trans vz, (congrArg (algebraMap C C₁) hu').trans vw⟩,?_⟩
  rintro u' ⟨ux,uy,uz,uw⟩
  exact uniq u' ⟨uv _ ⟨ux,uy⟩,uv' _ ⟨uz,uw⟩⟩
#print axioms arrowMergeFour20
end Q484.Crystal

