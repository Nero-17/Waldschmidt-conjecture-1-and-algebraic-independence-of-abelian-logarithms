import Q484.CrystalFull.TransportArrowMergeGridRead20
import Q484.CrystalFull.TransportArrowMergeCross20
namespace Q484.Crystal
universe u
set_option maxHeartbeats 6000000
open KaehlerDifferential
theorem arrowMergeGridPure20 (R : Type u) [CommRing R]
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
    [Algebra R A] [Algebra R B] [Algebra R C]
    [Algebra R B₀] [Algebra R B₁] [Algebra R C₀] [Algebra R C₁]
    [IsScalarTower R A B] [IsScalarTower R A C]
    [IsScalarTower R B B₀] [IsScalarTower R B B₁]
    [IsScalarTower R C C₀] [IsScalarTower R C C₁]
    {X Y : Type u} [CommRing X] [CommRing Y] [Algebra R X] [Algebra R Y]
    [Algebra X A] [Algebra Y A] [IsScalarTower R X A] [IsScalarTower R Y A]
    (P : TraceCechBasis R X Y A) (α : Ω[X⁄R]) (β : Ω[Y⁄R])

    (W : WeierstrassCurve.Affine R) [W.IsElliptic] (v : R × R)
    (h : pdAffineIntersection W →ₐ[R] B₁) (h' : pdAffineIntersection W →ₐ[R] C₀)
    (s₀ t₀ : B₀) (s₁ t₁ : B₁) (s₂ t₂ : C₀) (s₃ t₃ : C₁) :
    let u := ((traceTransportBasis W).vector v).val
    let x := t₀ - s₀
    let y := h u.2 - s₁ + t₁
    let z := -h' u.2 - s₂ + t₂
    let w := t₃ - s₃
    let δ := KaehlerDifferential.map R R X A α - KaehlerDifferential.map R R Y A β
    let f := IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)
    let g := IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)
    KaehlerDifferential.map R R B B₀ (KaehlerDifferential.map R R A B δ) = D R B₀ t₀ - D R B₀ s₀ →
    KaehlerDifferential.map R R B B₁ (KaehlerDifferential.map R R A B δ) =
      (pdPull (h.comp f) u.1.1 - D R B₁ s₁) - (pdPull (h.comp g) u.1.2 - D R B₁ t₁) →
    KaehlerDifferential.map R R C C₀ (KaehlerDifferential.map R R A C δ) =
      (pdPull (h'.comp g) u.1.2 - D R C₀ s₂) - (pdPull (h'.comp f) u.1.1 - D R C₀ t₂) →
    KaehlerDifferential.map R R C C₁ (KaehlerDifferential.map R R A C δ) = D R C₁ t₃ - D R C₁ s₃ →
    i x = j y → k z = m w →
    (∀ (p : B₀ →+* T₀) (s : C₀ →+* T₀),
      (∀ u, algebraMap T T₀ (l u) = p (algebraMap B B₀ u)) →
      (∀ v, algebraMap T T₀ (r v) = s (algebraMap C C₀ v)) → p x = s z) →
    (∀ (q : B₁ →+* T₁) (t : C₁ →+* T₁),
      (∀ u, algebraMap T T₁ (l u) = q (algebraMap B B₁ u)) →
      (∀ v, algebraMap T T₁ (r v) = t (algebraMap C C₁ v)) → q y = t w) →
    ∃! q : R × R, ∃ v : LinearMap.ker (kahlerTotalNext R X Y A), v.val.1 = (α,β) ∧
      algebraMap B B₀ (algebraMap A B v.val.2) = x ∧
      algebraMap B B₁ (algebraMap A B v.val.2) = y ∧
      algebraMap C C₀ (algebraMap A C v.val.2) = z ∧
      algebraMap C C₁ (algebraMap A C v.val.2) = w ∧
      curveCechForms R X Y A (P.equiv q) = Submodule.Quotient.mk v := by
  intro u x y z w δ f g dx dy dz dw hxy hzw hxz hyw
  exact arrowMergeGridRead20 R a b hab l r c d hcd i j k m x y z w hxy hzw hxz hyw P α β
    (dx.trans (map_sub (D R B₀) t₀ s₀).symm)
    (dy.trans (arrowMergeCross20 W h v s₁ t₁).1)
    (dz.trans (arrowMergeCross20 W h' v s₂ t₂).2)
    (dw.trans (map_sub (D R C₁) t₃ s₃).symm)
#print axioms arrowMergeGridPure20
end Q484.Crystal
