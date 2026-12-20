import Q484.HeightFull.MarkedUnitRechart

namespace Q484.Height.MarkedUnit
variable {G B F : Type} [AddCommGroup G] [AddCommGroup B] [Field F]
    (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ)
    (W : B → G) (hW : ∀ x, p (W x) = x)

def sectionConstant (a b c d : B) : Fˣ :=
  sectionFactor p κ W hW d d * sectionFactor p κ W hW (d+d) (c-(d+d)) /
    sectionFactor p κ W hW d (a-d) / sectionFactor p κ W hW d (b-d)

theorem translatedRechartScale (a b c d x y : B) :
    sectionError p κ (translatedSection W) (translatedSection_proj p W hW)
      a b c x y =
    sectionConstant p κ W hW a b c d *
      sectionFactor p κ W hW (a-d) (x-a) *
      sectionFactor p κ W hW (b-d) (y-b) *
      sectionFactor p κ W hW (x-d) (y-d) /
      sectionFactor p κ W hW (c-(d+d)) (x+y-c) := by
  rw [translatedRechart p κ W hW a b c d x y]
  unfold sectionConstant
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  simp only [mul_comm, mul_left_comm, mul_assoc]

variable {H C L : Type} [AddCommGroup H] [AddCommGroup C] [Field L]
    (q : H →+ C) (κ' : q.ker ≃+ Additive Lˣ)
    (V : C → H) (hV : ∀ x, q (V x) = x)
    (σ : F →+* L) (f : G →+ H) (g : B →+ C)
    (hκ : ∀ z : p.ker, ∀ w : q.ker, f z.val = w.val →
      Units.map σ.toMonoidHom (κ z).toMul = (κ' w).toMul)
    (hVmap : ∀ x, f (W x) = V (g x))

include hκ hVmap in
theorem map_sectionFactor (x y : B) :
    Units.map σ.toMonoidHom (sectionFactor p κ W hW x y) =
      sectionFactor q κ' V hV (g x) (g y) := by
  unfold sectionFactor
  apply hκ
  change f (W x + W y - W (x+y)) = V (g x) + V (g y) - V (g x + g y)
  rw [map_sub, map_add, hVmap, hVmap, hVmap, map_add]

include hκ hVmap in
theorem map_sectionConstant (a b c d : B) :
    Units.map σ.toMonoidHom (sectionConstant p κ W hW a b c d) =
      sectionConstant q κ' V hV (g a) (g b) (g c) (g d) := by
  unfold sectionConstant
  simp only [map_div, map_mul, map_sectionFactor p κ W hW q κ' V hV σ f g hκ hVmap,
    map_add, map_sub]

#print axioms translatedRechartScale
#print axioms map_sectionConstant
end Q484.Height.MarkedUnit

