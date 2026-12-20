import Q484.CrystalFull.TransportArrowMergeGrid20
import Q484.CrystalFull.TransportArrowMergeExact20
namespace Q484.Crystal
universe u
set_option maxHeartbeats 1200000
open KaehlerDifferential
theorem arrowMergeGridClosed20 (R : Type u) [CommRing R]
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
      (∀ v, algebraMap T T₁ (r v) = t (algebraMap C C₁ v)) → q y = t w)
    [Algebra R A] [Algebra R B] [Algebra R C]
    [Algebra R B₀] [Algebra R B₁] [Algebra R C₀] [Algebra R C₁]
    [IsScalarTower R A B] [IsScalarTower R A C]
    [IsScalarTower R B B₀] [IsScalarTower R B B₁]
    [IsScalarTower R C C₀] [IsScalarTower R C C₁]
    (ω : Ω[A⁄R])
    (dx : KaehlerDifferential.map R R B B₀ (KaehlerDifferential.map R R A B ω) = D R B₀ x)
    (dy : KaehlerDifferential.map R R B B₁ (KaehlerDifferential.map R R A B ω) = D R B₁ y)
    (dz : KaehlerDifferential.map R R C C₀ (KaehlerDifferential.map R R A C ω) = D R C₀ z)
    (dw : KaehlerDifferential.map R R C C₁ (KaehlerDifferential.map R R A C ω) = D R C₁ w) :
    ∃ u : A, algebraMap B B₀ (algebraMap A B u) = x ∧
      algebraMap B B₁ (algebraMap A B u) = y ∧
      algebraMap C C₀ (algebraMap A C u) = z ∧
      algebraMap C C₁ (algebraMap A C u) = w ∧ ω = D R A u := by
  obtain ⟨u,⟨ux,uy,uz,uw⟩,_⟩ := arrowMergeGrid20 a b hab l r c d hcd i j k m x y z w
    hxy hzw hxz hyw
  refine ⟨u,ux,uy,uz,uw,?_⟩
  apply arrowMergeExact20 R (B:=B) (C:=C) a b hab
  · apply arrowMergeExact20 R (B:=B₀) (C:=B₁) _ _ (hcd.map (algebraMap A B))
    · rw [ux,dx]
    · rw [uy,dy]
  · apply arrowMergeExact20 R (B:=C₀) (C:=C₁) _ _ (hcd.map (algebraMap A C))
    · rw [uz,dz]
    · rw [uw,dw]
#print axioms arrowMergeGridClosed20
end Q484.Crystal
