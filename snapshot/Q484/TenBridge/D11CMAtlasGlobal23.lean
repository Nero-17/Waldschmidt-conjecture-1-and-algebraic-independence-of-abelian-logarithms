import Q484.TenBridge.D11CMGlobal23
import Q484.TenBridge.D11CMAtlas23

namespace Q484.TenBridge
open Q484.Geometry Q484.Local CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [local instance] sectionAlgebra

variable {T : Over (Spec (.of Ω))} (V : T.left.OpenCover.{0})
    (y : V.I₀ → Bool)
    (e : ∀ i : V.I₀, Over.mk (V.f i ≫ T.hom) ≅ Over.mk (chartBase Ω (D11CMRing23 (y i))))
    (i j : V.I₀)

abbrev d11CMinter23 : Over (Spec (.of Ω)) :=
  Over.mk (pullback.fst (V.f i) (V.f j) ≫ V.f i ≫ T.hom)

theorem d11CMleftBase23 :
    (pullback.fst (V.f i) (V.f j) ≫ (e i).hom.left) ≫ chartBase Ω (D11CMRing23 (y i)) =
      (d11CMinter23 (T := T) V i j).hom := by
  have h : (e i).hom.left ≫ chartBase Ω (D11CMRing23 (y i)) = V.f i ≫ T.hom :=
    Over.w (e i).hom
  rw [Category.assoc,h]
  rfl

theorem d11CMrightBase23 :
    (pullback.snd (V.f i) (V.f j) ≫ (e j).hom.left) ≫ chartBase Ω (D11CMRing23 (y j)) =
      (d11CMinter23 (T := T) V i j).hom := by
  have h : (e j).hom.left ≫ chartBase Ω (D11CMRing23 (y j)) = V.f j ≫ T.hom :=
    Over.w (e j).hom
  rw [Category.assoc,h,← Category.assoc,← pullback.condition,Category.assoc]
  rfl

theorem d11CMatlasGlobal23
    (h : d11CMmatch23 (y i) (y j)
      (d11CMglobal23 (T := d11CMinter23 (T := T) V i j) (a := y i) _
        (d11CMleftBase23 (T := T) V y e i j))
      (d11CMglobal23 (T := d11CMinter23 (T := T) V i j) (a := y j) _
        (d11CMrightBase23 (T := T) V y e i j))) :
    ∃ (R : Type) (instR : CommRing R) (algR : Algebra Ω R)
      (v : D11CMRing23 (y i) →ₐ[Ω] R) (w : D11CMRing23 (y j) →ₐ[Ω] R)
      (q : pullback (V.f i) (V.f j) ⟶ Spec (.of R)),
      d11CMmatch23 (y i) (y j) v w ∧
      pullback.fst (V.f i) (V.f j) ≫ (e i).hom.left = q ≫ Spec.map (CommRingCat.ofHom v.toRingHom) ∧
      pullback.snd (V.f i) (V.f j) ≫ (e j).hom.left = q ≫ Spec.map (CommRingCat.ofHom w.toRingHom) := by
  let X := d11CMinter23 (T := T) V i j
  refine ⟨Γ(X.left, ⊤), inferInstance, sectionAlgebra (A := X) ⊤, _, _, X.left.toSpecΓ,
    h, ?_, ?_⟩
  · exact d11CMglobal_spec23 (T := X) (a := y i) _ (d11CMleftBase23 (T := T) V y e i j)
  · exact d11CMglobal_spec23 (T := X) (a := y j) _ (d11CMrightBase23 (T := T) V y e i j)

#print axioms d11CMatlasGlobal23
end
end Q484.TenBridge
