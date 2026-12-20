import Mathlib

namespace Q484.CrystalFull
universe u

theorem pdModelGridLiftUnique20 {A B C T B₀ C₀ T₀ : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    [CommRing B₀] [CommRing C₀] [CommRing T₀]
    [Algebra A B] [Algebra A C] [Algebra A T]
    [Algebra B B₀] [Algebra C C₀] [Algebra T T₀]
    (l : B →ₐ[A] T) (r : C →ₐ[A] T) (c : A)
    [IsLocalization.Away (algebraMap A B c) B₀]
    [IsLocalization.Away (algebraMap A C c) C₀]
    (p : B₀ →+* T₀) (s : C₀ →+* T₀)
    (hp : ∀ u, algebraMap T T₀ (l u) = p (algebraMap B B₀ u))
    (hs : ∀ v, algebraMap T T₀ (r v) = s (algebraMap C C₀ v))
    {x : B₀} {z : C₀} (h : p x = s z) :
    ∀ (q : B₀ →+* T₀) (t : C₀ →+* T₀),
      (∀ u, algebraMap T T₀ (l u) = q (algebraMap B B₀ u)) →
      (∀ v, algebraMap T T₀ (r v) = t (algebraMap C C₀ v)) → q x = t z := by
  intro q t hq ht
  have eq : q = p := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A B c))
    apply RingHom.ext
    intro u
    exact (hq u).symm.trans (hp u)
  have et : t = s := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A C c))
    apply RingHom.ext
    intro v
    exact (ht v).symm.trans (hs v)
  exact eq.symm ▸ et.symm ▸ h

#print axioms pdModelGridLiftUnique20
end Q484.CrystalFull
