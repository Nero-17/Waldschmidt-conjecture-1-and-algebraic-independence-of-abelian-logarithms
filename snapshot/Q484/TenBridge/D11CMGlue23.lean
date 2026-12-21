import Q484.TenBridge.D11CMSpec23
namespace Q484.TenBridge
open Q484.Geometry Q484.Local Q484.Curve Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {T : Over (Spec (.of Ω))} (V : T.left.OpenCover.{0})
    (y : V.I₀ → Bool)
    (e : ∀ i : V.I₀, Over.mk (V.f i ≫ T.hom) ≅ Over.mk (chartBase Ω (D11CMRing23 (y i))))

def d11CMlocal23 (i : V.I₀) : Over.mk (V.f i ≫ T.hom) ⟶ T :=
  (e i).hom ≫ d11CMSpec23 (y i) ≫ (e i).inv ≫ Over.homMk (V.f i) rfl

theorem d11CMglue23
    (overlap : ∀ i j : V.I₀,
      pullback.fst (V.f i) (V.f j) ≫ (d11CMlocal23 (T := T) V y e i).left =
      pullback.snd (V.f i) (V.f j) ≫ (d11CMlocal23 (T := T) V y e j).left) :
    ∃ g : T ⟶ T, ∀ i : V.I₀,
      (Over.homMk (V.f i) rfl : Over.mk (V.f i ≫ T.hom) ⟶ T) ≫ g =
        d11CMlocal23 (T := T) V y e i := by
  let f := V.glueMorphisms (fun i => (d11CMlocal23 (T := T) V y e i).left) overlap
  have hf : f ≫ T.hom = T.hom := by
    apply V.hom_ext
    intro i
    unfold f
    rw [← Category.assoc,V.ι_glueMorphisms,Over.w]
    rfl
  refine ⟨Over.homMk f hf,fun i => ?_⟩
  apply Over.OverMorphism.ext
  change V.f i ≫ f = _
  unfold f
  rw [V.ι_glueMorphisms]

theorem d11CMtransition23 (R : Type*) [CommRing R] [Algebra Ω R]
    (x z t w : R) (h₁ : x * w = t) (h₂ : z * w = 1) :
    (-x) * (-algebraMap Ω R algebraicI * w) = algebraMap Ω R algebraicI * t ∧
    (algebraMap Ω R algebraicI * z) * (-algebraMap Ω R algebraicI * w) = 1 := by
  have hi : algebraMap Ω R algebraicI ^ 2 = -1 := by
    rw [← map_pow, algebraicI_sq, map_neg, map_one]
  constructor
  · rw [← h₁]
    ring
  · calc
      _ = -(algebraMap Ω R algebraicI ^ 2) * (z * w) := by ring
      _ = 1 := by rw [hi,h₂,neg_neg,one_mul]

#print axioms d11CMglue23
#print axioms d11CMtransition23
end
end Q484.TenBridge
