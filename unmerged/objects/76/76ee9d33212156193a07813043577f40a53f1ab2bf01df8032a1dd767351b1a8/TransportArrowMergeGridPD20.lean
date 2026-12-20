import Q484.CrystalFull.TransportArrowMergeGridRead20
import Q484.CrystalFull.TransportArrowMergeMixed20
namespace Q484.Crystal
universe u
set_option maxHeartbeats 6000000
open KaehlerDifferential
theorem arrowMergeGridPD20 (R : Type u) [CommRing R]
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
    {J₀ J₁ J₂ J₃ : Type u}
    (E₀ : PrimitiveSystem R W.CoordinateRing B₀ J₀)
    (E₁ : PrimitiveSystem R (pdAffineIntersection W) B₁ J₁)
    (E₂ : PrimitiveSystem R (pdAffineIntersection W) C₀ J₂)
    (E₃ : PrimitiveSystem R (pdInfinityRing W) C₁ J₃)
    (i₀ j₀ : J₀) (i₁ j₁ : J₁) (i₂ j₂ : J₂) (i₃ j₃ : J₃)
    (s₀ t₀ : B₀) (s₁ t₁ : B₁) (s₂ t₂ : C₀) (s₃ t₃ : C₁) :
    let u := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) u.1.2
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) u.1.1
    let x := -E₀.integral i₀ j₀ u.1.1 - s₀ + t₀
    let y := E₁.f i₁ u.2 - E₁.integral i₁ j₁ ω - s₁ + t₁
    let z := -(E₂.f j₂ u.2 - E₂.integral j₂ i₂ ω) - s₂ + t₂
    let w := -E₃.integral i₃ j₃ u.1.2 - s₃ + t₃
    let δ := KaehlerDifferential.map R R X A α - KaehlerDifferential.map R R Y A β
    KaehlerDifferential.map R R B B₀ (KaehlerDifferential.map R R A B δ) =
      (E₀.pull i₀ u.1.1 - D R B₀ s₀) - (E₀.pull j₀ u.1.1 - D R B₀ t₀) →
    KaehlerDifferential.map R R B B₁ (KaehlerDifferential.map R R A B δ) =
      (E₁.pull i₁ η - D R B₁ s₁) - (E₁.pull j₁ ω - D R B₁ t₁) →
    KaehlerDifferential.map R R C C₀ (KaehlerDifferential.map R R A C δ) =
      (E₂.pull i₂ ω - D R C₀ s₂) - (E₂.pull j₂ η - D R C₀ t₂) →
    KaehlerDifferential.map R R C C₁ (KaehlerDifferential.map R R A C δ) =
      (E₃.pull i₃ u.1.2 - D R C₁ s₃) - (E₃.pull j₃ u.1.2 - D R C₁ t₃) →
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
  intro u ω η x y z w δ dx dy dz dw hxy hzw hxz hyw
  exact arrowMergeGridRead20 R a b hab l r c d hcd i j k m x y z w hxy hzw hxz hyw P α β
    (dx.trans (arrowMergeSame20 E₀ i₀ j₀ u.1.1 s₀ t₀))
    (dy.trans (arrowMergeMixed20 W E₁ v i₁ j₁ s₁ t₁).1)
    (dz.trans (arrowMergeMixed20 W E₂ v j₂ i₂ s₂ t₂).2)
    (dw.trans (arrowMergeSame20 E₃ i₃ j₃ u.1.2 s₃ t₃))
#print axioms arrowMergeGridPD20
end Q484.Crystal
