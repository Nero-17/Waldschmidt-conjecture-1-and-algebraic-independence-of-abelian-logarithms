import Q484.CrystalFull.TransportArrowMergeGridCycle20
import Q484.CrystalFull.TransportArrowMergeClass20
namespace Q484.Crystal
universe u
set_option maxHeartbeats 4000000
open KaehlerDifferential
theorem arrowMergeGridRead20 (R : Type u) [CommRing R]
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
    {X Y : Type u} [CommRing X] [CommRing Y] [Algebra R X] [Algebra R Y]
    [Algebra X A] [Algebra Y A] [IsScalarTower R X A] [IsScalarTower R Y A]
    (P : TraceCechBasis R X Y A) (α : Ω[X⁄R]) (β : Ω[Y⁄R])

    (dx : KaehlerDifferential.map R R B B₀ (KaehlerDifferential.map R R A B (KaehlerDifferential.map R R X A α - KaehlerDifferential.map R R Y A β)) = D R B₀ x)
    (dy : KaehlerDifferential.map R R B B₁ (KaehlerDifferential.map R R A B (KaehlerDifferential.map R R X A α - KaehlerDifferential.map R R Y A β)) = D R B₁ y)
    (dz : KaehlerDifferential.map R R C C₀ (KaehlerDifferential.map R R A C (KaehlerDifferential.map R R X A α - KaehlerDifferential.map R R Y A β)) = D R C₀ z)
    (dw : KaehlerDifferential.map R R C C₁ (KaehlerDifferential.map R R A C (KaehlerDifferential.map R R X A α - KaehlerDifferential.map R R Y A β)) = D R C₁ w) :
    ∃! q : R × R, ∃ v : LinearMap.ker (kahlerTotalNext R X Y A), v.val.1 = (α,β) ∧
      algebraMap B B₀ (algebraMap A B v.val.2) = x ∧
      algebraMap B B₁ (algebraMap A B v.val.2) = y ∧
      algebraMap C C₀ (algebraMap A C v.val.2) = z ∧
      algebraMap C C₁ (algebraMap A C v.val.2) = w ∧
      curveCechForms R X Y A (P.equiv q) = Submodule.Quotient.mk v := by
  obtain ⟨v,hv,vx,vy,vz,vw⟩ := arrowMergeGridCycle20 R a b hab l r c d hcd i j k m
    x y z w hxy hzw hxz hyw α β dx dy dz dw
  let E := P.equiv.trans (curveCechForms R X Y A)
  refine ⟨E.symm (Submodule.Quotient.mk v),
    ⟨v,hv,vx,vy,vz,vw,E.apply_symm_apply _⟩,?_⟩
  rintro q ⟨u,hu,ux,uy,uz,uw,eq⟩
  have uv : u = v := by
    apply Subtype.ext
    refine Prod.ext (hu.trans hv.symm) ?_
    exact (arrowMergeGrid20 a b hab l r c d hcd i j k m x y z w hxy hzw hxz hyw).unique
      ⟨ux,uy,uz,uw⟩ ⟨vx,vy,vz,vw⟩
  rw [uv] at eq
  exact E.injective (eq.trans (E.apply_symm_apply _).symm)
#print axioms arrowMergeGridRead20
end Q484.Crystal
