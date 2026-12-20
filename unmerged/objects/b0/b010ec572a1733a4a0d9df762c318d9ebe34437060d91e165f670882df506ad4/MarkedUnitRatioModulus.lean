import Q484.HeightFull.MarkedUnitRatioLocal
import Q484.HeightFull.MarkedUnitScaleLoss

namespace Q484.Height.MarkedUnit
open Real
variable {F B L : Type} [Field F] [AddCommGroup B] [NormedField L]

theorem ratio_modulus (τ : F →+* L) (X : B → L) (M : B → B → L)
    (q u w : B) (t : Fin 3 → B) (c b : Fˣ) (r : L) (D R H : ℝ)
    (hD : 0 ≤ D) (hr' : ‖r⁻¹‖ ≤ exp D)
    (place : (R = 100*exp D ∧ H = log (600^3*1200) + 7*D) ∨
      (IsUltrametricDist L ∧ R = exp D ∧ H = 7*D))
    (hp : τ (c : F) * τ (b : F) = (X q-X (u+w))/((X q-X u)*(X q-X w)))
    (h2 : (2 : L) ≠ 0) (hr : r ≠ 0)
    (hu : u ≠ 0) (hv : w ≠ 0) (hq : q ≠ 0) (hw : u+w ≠ 0)
    (ht : u+w+q ≠ 0) (ht' : u+w-q ≠ 0)
    (hinj : Function.Injective t) (ha : ∀ i, t i ≠ 0) (he : ∀ i, t i ≠ q)
    (hX : pairWindow q t X R u w)
    (hs : ∀ x y, validPair {0} x y → M x y ^ 2 = X x + X y + X (x+y))
    (hf : ratioFormula M q u w t (τ (c : F))) (hg : ratioFormula M q (-u) (-w) t (τ (b : F)))
    (bu : InputSlopes (X u) (X q) r R) (bv : InputSlopes (X w) (X q) r R) :
    |modulus (NumberField.place τ) c| ≤ H := by
  have hn : -u + -w + q ≠ 0 := by
    rw [show -u + -w + q = -(u+w-q) by abel]
    exact neg_ne_zero.mpr ht'
  have h := ratioLocal X M q u w t (τ (c : F)) (τ (b : F)) r R
    ((map_ne_zero τ).mpr b.ne_zero)
    hp h2 hr hu hv hq hw ht hn hinj ha he hX hs hf hg bu bv
  have hmax : max ‖τ (c : F)‖ ‖(τ (c : F))⁻¹‖ ≤ exp H := by
    rcases place with ⟨rfl,rfl⟩ | ⟨inst,rfl,rfl⟩
    · exact h.1.trans (scaleLossArchExp hD hr')
    · exact h.2.trans (scaleLossUltraExp hD hr')
  apply modulus_abs
  · exact (max_le_iff.mp hmax).1
  · change ‖τ ↑c⁻¹‖ ≤ _
    rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact (max_le_iff.mp hmax).2

#print axioms ratio_modulus
end Q484.Height.MarkedUnit


