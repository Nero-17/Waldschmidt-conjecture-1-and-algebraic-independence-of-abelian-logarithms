import Q484.TenBridge.D11CMGlue23
import Q484.TenBridge.D11CMPoint23
namespace Q484.TenBridge
open Q484.Geometry Q484.Local Q484.Curve Q484.Rank CategoryTheory AlgebraicGeometry
open MvPolynomial
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2200000

def d11CMvalueAtlas23 (y : Bool) (v : D11CMRing23 y →ₐ[Ω] Ω) :
    Over.mk (chartBase Ω Ω) ⟶ Over.mk (chartBase Ω (D11CMRing23 y)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom v.toRingHom)) (by
    change Spec.map _ ≫ chartBase Ω (D11CMRing23 y) = chartBase Ω Ω
    rw [chartBase, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact v.commutes a)

variable {T S : Over (Spec (.of Ω))} (V : T.left.OpenCover.{0})
    (y : V.I₀ → Bool)
    (e : ∀ i : V.I₀, Over.mk (V.f i ≫ T.hom) ≅ Over.mk (chartBase Ω (D11CMRing23 (y i))))
    (s : S ⟶ Over.mk (chartBase Ω Ω))

def d11CMviaAtlas23 (i : V.I₀) (v : D11CMRing23 (y i) →ₐ[Ω] Ω) : S ⟶ T :=
  s ≫ d11CMvalueAtlas23 (y i) v ≫ (e i).inv ≫ Over.homMk (V.f i) rfl

local notation "pt" => d11CMviaAtlas23 (T := T) V y e s

theorem d11CMreadAtlas23 (g : T ⟶ T)
    (glue : ∀ i : V.I₀, (Over.homMk (V.f i) rfl : Over.mk (V.f i ≫ T.hom) ⟶ T) ≫ g =
      d11CMlocal23 (T := T) V y e i)
    (P : (S ⟶ T) → Fin 3 → Ω)
    (cover : ∀ x : S ⟶ T, ∃ i v, x = pt i v)
    (coord : ∀ i v, P (pt i v) (if y i then 1 else 2) ≠ 0 ∧
      ∀ k, v (Ideal.Quotient.mkₐ Ω (d11CMideal23 (y i)) (X k)) =
        d11CMratios23 (y i) (P (pt i v)) k) :
    ∀ x : S ⟶ T,
      let R := ![(-algebraicI)^2 * P x 0, (-algebraicI)^3 * P x 1, P x 2]
      ∃ j : Fin 3, P (x ≫ g) j ≠ 0 ∧ R j ≠ 0 ∧
        ∀ k, P (x ≫ g) k / P (x ≫ g) j = R k / R j := by
  intro x
  obtain ⟨i,v,rfl⟩ := cover x
  let w := v.comp (d11CMpull23 (y i))
  have hv : d11CMvalueAtlas23 (y i) v ≫ d11CMSpec23 (y i) = d11CMvalueAtlas23 (y i) w := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom v.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (d11CMpull23 (y i)).toRingHom) =
      Spec.map (CommRingCat.ofHom w.toRingHom)
    rw [← Spec.map_comp]
    rfl
  have act : pt i v ≫ g = pt i w := by
    simp only [d11CMviaAtlas23, Category.assoc, glue, d11CMlocal23,
      Iso.inv_hom_id_assoc, ← hv]
  rw [act]
  exact d11CMpoint23 (y i) (P (pt i v)) (P (pt i w)) v
    (coord i v).1 (coord i w).1 (coord i v).2 (coord i w).2

#print axioms d11CMreadAtlas23
end
end Q484.TenBridge
