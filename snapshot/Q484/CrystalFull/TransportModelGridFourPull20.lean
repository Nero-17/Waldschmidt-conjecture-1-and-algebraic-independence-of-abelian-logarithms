import Q484.CrystalFull.TransportModelGridFourForms20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
local notation "Ωm" => KaehlerDifferential.map
set_option maxHeartbeats 5000000
theorem pdGridFourPull20 (R : Type u) [CommRing R]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] (v : R × R)
    {X X₀ X₁ X₂ : Type u} [CommRing X] [CommRing X₀] [CommRing X₁] [CommRing X₂]
    [Algebra R X] [Algebra R X₀] [Algebra R X₁] [Algebra R X₂]
    [Algebra X X₀] [Algebra X X₁] [Algebra X X₂] [Algebra X₀ X₂] [Algebra X₁ X₂]
    [IsScalarTower R X X₀] [IsScalarTower R X X₁] [IsScalarTower R X X₂]
    [IsScalarTower R X₀ X₂] [IsScalarTower R X₁ X₂]
    [IsScalarTower X X₀ X₂] [IsScalarTower X X₁ X₂]
    (aX bX : X) (hX : IsCoprime aX bX)
    [IsLocalization.Away aX X₀] [IsLocalization.Away bX X₁]
    [IsLocalization.Away (aX*bX) X₂] [IsLocalization.Away (algebraMap X X₁ aX) X₂]
    {LX MX JX : Type u}
    (PX : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) X₀ X₁ X₂ LX MX JX)
    (iX : LX) (jX : MX)
    (lX : PX.left.pull iX = freeFormPull (PX.left.f iX))
    (rX : PX.right.pull jX = freeFormPull (PX.right.f jX))
    {Y Y₀ Y₁ Y₂ : Type u} [CommRing Y] [CommRing Y₀] [CommRing Y₁] [CommRing Y₂]
    [Algebra R Y] [Algebra R Y₀] [Algebra R Y₁] [Algebra R Y₂]
    [Algebra Y Y₀] [Algebra Y Y₁] [Algebra Y Y₂] [Algebra Y₀ Y₂] [Algebra Y₁ Y₂]
    [IsScalarTower R Y Y₀] [IsScalarTower R Y Y₁] [IsScalarTower R Y Y₂]
    [IsScalarTower R Y₀ Y₂] [IsScalarTower R Y₁ Y₂]
    [IsScalarTower Y Y₀ Y₂] [IsScalarTower Y Y₁ Y₂]
    (aY bY : Y) (hY : IsCoprime aY bY)
    [IsLocalization.Away aY Y₀] [IsLocalization.Away bY Y₁]
    [IsLocalization.Away (aY*bY) Y₂] [IsLocalization.Away (algebraMap Y Y₁ aY) Y₂]
    {LY MY JY : Type u}
    (PY : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) Y₀ Y₁ Y₂ LY MY JY)
    (iY : LY) (jY : MY)
    (lY : PY.left.pull iY = freeFormPull (PY.left.f iY))
    (rY : PY.right.pull jY = freeFormPull (PY.right.f jY))
    :
    let u := ((traceTransportBasis W).vector v).val
    ∃ (s₀ : X₀) (s₁ : X₁) (t₀ : Y₀) (t₁ : Y₁) (α : Ω[X⁄R]) (β : Ω[Y⁄R]),
      algebraMap X₀ X₂ s₀ - algebraMap X₁ X₂ s₁ = (PX.oneMap iX jX u).2 ∧
      algebraMap Y₀ Y₂ t₀ - algebraMap Y₁ Y₂ t₁ = (PY.oneMap iY jY u).2 ∧
      curveCechForms R X₀ X₁ X₂ (PX.homologyMap iX jX ((traceTransportBasis W).equiv v)) =
        kahlerAffineEquiv R X₀ X₁ X₂ aX bX hX (Submodule.Quotient.mk α) ∧
      curveCechForms R Y₀ Y₁ Y₂ (PY.homologyMap iY jY ((traceTransportBasis W).equiv v)) =
        kahlerAffineEquiv R Y₀ Y₁ Y₂ aY bY hY (Submodule.Quotient.mk β) ∧
      (∀ {Z H S : Type u} [CommRing Z] [CommRing H] [CommRing S]
        [Algebra R Z] [Algebra R H] [Algebra R S] [Algebra X Z] [Algebra Y Z] [Algebra Z H] [Algebra H S]
        [IsScalarTower R X Z] [IsScalarTower R Y Z] [IsScalarTower R Z H] [IsScalarTower R H S]
        (p : X₀ →ₐ[R] S) (q : Y₀ →ₐ[R] S) {J : Type u} (E : PrimitiveSystem R W.CoordinateRing S J) (i j : J),
        p.comp (IsScalarTower.toAlgHom R X X₀) = (IsScalarTower.toAlgHom R H S).comp
          ((IsScalarTower.toAlgHom R Z H).comp (IsScalarTower.toAlgHom R X Z)) →
        q.comp (IsScalarTower.toAlgHom R Y Y₀) = (IsScalarTower.toAlgHom R H S).comp
          ((IsScalarTower.toAlgHom R Z H).comp (IsScalarTower.toAlgHom R Y Z)) →
        (∀ a, E.pull a = freeFormPull (E.f a)) →
        p.comp (PX.left.f iX) = E.f i →
        q.comp (PY.left.f iY) = E.f j →
        Ωm R R H S (Ωm R R Z H (Ωm R R X Z α - Ωm R R Y Z β)) =
          (E.pull i u.1.1 - D R S (p s₀)) -
          (E.pull j u.1.1 - D R S (q t₀))) ∧
      (∀ {Z H S : Type u} [CommRing Z] [CommRing H] [CommRing S]
        [Algebra R Z] [Algebra R H] [Algebra R S] [Algebra X Z] [Algebra Y Z] [Algebra Z H] [Algebra H S]
        [IsScalarTower R X Z] [IsScalarTower R Y Z] [IsScalarTower R Z H] [IsScalarTower R H S]
        (p : X₀ →ₐ[R] S) (q : Y₁ →ₐ[R] S) {J : Type u} (E : PrimitiveSystem R (pdAffineIntersection W) S J) (i j : J),
        p.comp (IsScalarTower.toAlgHom R X X₀) = (IsScalarTower.toAlgHom R H S).comp
          ((IsScalarTower.toAlgHom R Z H).comp (IsScalarTower.toAlgHom R X Z)) →
        q.comp (IsScalarTower.toAlgHom R Y Y₁) = (IsScalarTower.toAlgHom R H S).comp
          ((IsScalarTower.toAlgHom R Z H).comp (IsScalarTower.toAlgHom R Y Z)) →
        (∀ a, E.pull a = freeFormPull (E.f a)) →
        p.comp (PX.left.f iX) = (E.f i).comp (IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)) →
        q.comp (PY.right.f jY) = (E.f j).comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)) →
        Ωm R R H S (Ωm R R Z H (Ωm R R X Z α - Ωm R R Y Z β)) =
          (E.pull i (Ωm R R W.CoordinateRing (pdAffineIntersection W) u.1.1) - D R S (p s₀)) -
          (E.pull j (Ωm R R (pdInfinityRing W) (pdAffineIntersection W) u.1.2) - D R S (q t₁))) ∧
      (∀ {Z H S : Type u} [CommRing Z] [CommRing H] [CommRing S]
        [Algebra R Z] [Algebra R H] [Algebra R S] [Algebra X Z] [Algebra Y Z] [Algebra Z H] [Algebra H S]
        [IsScalarTower R X Z] [IsScalarTower R Y Z] [IsScalarTower R Z H] [IsScalarTower R H S]
        (p : X₁ →ₐ[R] S) (q : Y₀ →ₐ[R] S) {J : Type u} (E : PrimitiveSystem R (pdAffineIntersection W) S J) (i j : J),
        p.comp (IsScalarTower.toAlgHom R X X₁) = (IsScalarTower.toAlgHom R H S).comp
          ((IsScalarTower.toAlgHom R Z H).comp (IsScalarTower.toAlgHom R X Z)) →
        q.comp (IsScalarTower.toAlgHom R Y Y₀) = (IsScalarTower.toAlgHom R H S).comp
          ((IsScalarTower.toAlgHom R Z H).comp (IsScalarTower.toAlgHom R Y Z)) →
        (∀ a, E.pull a = freeFormPull (E.f a)) →
        p.comp (PX.right.f jX) = (E.f i).comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)) →
        q.comp (PY.left.f iY) = (E.f j).comp (IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)) →
        Ωm R R H S (Ωm R R Z H (Ωm R R X Z α - Ωm R R Y Z β)) =
          (E.pull i (Ωm R R (pdInfinityRing W) (pdAffineIntersection W) u.1.2) - D R S (p s₁)) -
          (E.pull j (Ωm R R W.CoordinateRing (pdAffineIntersection W) u.1.1) - D R S (q t₀))) ∧
      (∀ {Z H S : Type u} [CommRing Z] [CommRing H] [CommRing S]
        [Algebra R Z] [Algebra R H] [Algebra R S] [Algebra X Z] [Algebra Y Z] [Algebra Z H] [Algebra H S]
        [IsScalarTower R X Z] [IsScalarTower R Y Z] [IsScalarTower R Z H] [IsScalarTower R H S]
        (p : X₁ →ₐ[R] S) (q : Y₁ →ₐ[R] S) {J : Type u} (E : PrimitiveSystem R (pdInfinityRing W) S J) (i j : J),
        p.comp (IsScalarTower.toAlgHom R X X₁) = (IsScalarTower.toAlgHom R H S).comp
          ((IsScalarTower.toAlgHom R Z H).comp (IsScalarTower.toAlgHom R X Z)) →
        q.comp (IsScalarTower.toAlgHom R Y Y₁) = (IsScalarTower.toAlgHom R H S).comp
          ((IsScalarTower.toAlgHom R Z H).comp (IsScalarTower.toAlgHom R Y Z)) →
        (∀ a, E.pull a = freeFormPull (E.f a)) →
        p.comp (PX.right.f jX) = E.f i →
        q.comp (PY.right.f jY) = E.f j →
        Ωm R R H S (Ωm R R Z H (Ωm R R X Z α - Ωm R R Y Z β)) =
          (E.pull i u.1.2 - D R S (p s₁)) -
          (E.pull j u.1.2 - D R S (q t₁))) := by
  intro u
  obtain ⟨s₀,s₁,t₀,t₁,α,β,sx,sy,cx,cy,h₀,h₁,h₂,h₃⟩ :=
    pdGridFourForms20 R W v aX bX hX PX iX jX lX rX aY bY hY PY iY jY lY rY
  refine ⟨s₀,s₁,t₀,t₁,α,β,sx,sy,cx,cy,?_,?_,?_,?_⟩
  · intro Z H S _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q J E i j hp hq ep hi hj
    rw [h₀ (Z:=Z) (H:=H) p q hp hq,ep i,ep j,hi,hj]
  · intro Z H S _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q J E i j hp hq ep hi hj
    rw [h₁ (Z:=Z) (H:=H) p q hp hq,ep i,ep j,hi,hj,pdGridFormRestrict20,pdGridFormRestrict20]
  · intro Z H S _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q J E i j hp hq ep hi hj
    rw [h₂ (Z:=Z) (H:=H) p q hp hq,ep i,ep j,hi,hj,pdGridFormRestrict20,pdGridFormRestrict20]
  · intro Z H S _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q J E i j hp hq ep hi hj
    rw [h₃ (Z:=Z) (H:=H) p q hp hq,ep i,ep j,hi,hj]
#print axioms pdGridFourPull20
end Q484.CrystalFull
