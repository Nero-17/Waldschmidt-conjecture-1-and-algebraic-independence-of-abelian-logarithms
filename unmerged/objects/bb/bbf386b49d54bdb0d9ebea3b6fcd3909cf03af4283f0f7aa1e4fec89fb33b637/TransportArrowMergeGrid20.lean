import Q484.CrystalFull.TransportArrowMergeFour20
import Q484.CrystalFull.TransportArrowMergeLift20
namespace Q484.Crystal
universe u
set_option maxHeartbeats 1200000
theorem arrowMergeGrid20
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
    (c d : A) (hcd : IsCoprime c d)
    [IsLocalization.Away (algebraMap A B c) B₀] [IsLocalization.Away (algebraMap A B d) B₁]
    [IsLocalization.Away (algebraMap A B c * algebraMap A B d) B₂]
    (i : B₀ →ₐ[B] B₂) (j : B₁ →ₐ[B] B₂)
    [IsLocalization.Away (algebraMap A C c) C₀] [IsLocalization.Away (algebraMap A C d) C₁]
    [IsLocalization.Away (algebraMap A C c * algebraMap A C d) C₂]
    (k : C₀ →ₐ[C] C₂) (m : C₁ →ₐ[C] C₂)
    [IsLocalization.Away (algebraMap A T c) T₀] [IsLocalization.Away (algebraMap A T d) T₁]
    (x : B₀) (y : B₁) (z : C₀) (w : C₁)
    (hxy : i x = j y) (hzw : k z = m w)
    (hxz : ∀ (p : B₀ →+* T₀) (s : C₀ →+* T₀),
      (∀ u, algebraMap T T₀ (l u) = p (algebraMap B B₀ u)) →
      (∀ v, algebraMap T T₀ (r v) = s (algebraMap C C₀ v)) → p x = s z)
    (hyw : ∀ (q : B₁ →+* T₁) (t : C₁ →+* T₁),
      (∀ u, algebraMap T T₁ (l u) = q (algebraMap B B₁ u)) →
      (∀ v, algebraMap T T₁ (r v) = t (algebraMap C C₁ v)) → q y = t w) :
    ∃! u : A, algebraMap B B₀ (algebraMap A B u) = x ∧
      algebraMap B B₁ (algebraMap A B u) = y ∧
      algebraMap C C₀ (algebraMap A C u) = z ∧
      algebraMap C C₁ (algebraMap A C u) = w := by
  obtain ⟨p,hp⟩ := arrowMergeLift20 l c B₀ T₀
  obtain ⟨q,hq⟩ := arrowMergeLift20 l d B₁ T₁
  obtain ⟨s,hs⟩ := arrowMergeLift20 r c C₀ T₀
  obtain ⟨t,ht⟩ := arrowMergeLift20 r d C₁ T₁
  exact arrowMergeFour20 a b hab l r _ _ (hcd.map (algebraMap A B)) i j
    _ _ (hcd.map (algebraMap A C)) k m _ _ (hcd.map (algebraMap A T))
    p q s t hp hq hs ht x y z w hxy hzw (hxz p s hp hs) (hyw q t hq ht)
#print axioms arrowMergeGrid20
end Q484.Crystal
