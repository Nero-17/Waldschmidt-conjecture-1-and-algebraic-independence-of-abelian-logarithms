import Q484.HeightFull.MarkedUnitDescent
import Q484.HeightFull.MarkedUnitRatioLocal
import Q484.HeightFull.MarkedUnitTranslate

namespace Q484.Height.MarkedUnit
open Q484.HeightGrid
variable {G B C F L : Type} [AddCommGroup G] [AddCommGroup B] [AddCommGroup C]
    [Field F] [NormedField L]

def ratioBase (M : B → B → F) (q u v : B) (t : Fin 3 → B) (k : F) : Prop :=
  ∀ i, let a := t i
    validPair {0} a (q-a) → validPair {0} u a → validPair {0} v (q-a) →
    validPair {0} (u+a) (v+(q-a)) → k⁻¹ =
      M a (q-a) - M u a - M v (q-a) - M (u+a) (v+(q-a))

theorem ratioBase.map {M : B → B → F} {q u v : B} {t : Fin 3 → B} {k : F}
    (h : ratioBase M q u v t k) (τ : F →+* L) :
    ratioFormula (fun x y => τ (M x y)) q u v t (τ k) := by
  intro i _ a b c e
  rw [← map_inv₀,h i a b c e,map_sub,map_sub,map_sub]

variable (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ) (W : B → G) (hW : ∀ x, p (W x) = x)
    (σ : F →+* ℂ) {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    (ι : B →+ C) (π : ℂ →+ C) (nz : ∀ a z, π z = ι a → a ≠ 0 → S z ≠ 0)
    (q u v : B) (w x y : ℂ) (ew : π w = ι q) (ex : π x = ι u) (ey : π y = ι v)
    (hu : u ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0) (hs : u+v ≠ 0)
    (hvq : v+q ≠ 0) (huq : u+q ≠ 0) (ht : u+v+q ≠ 0)
    (hc : σ (sectionFactor p κ W hW u v : F) = sigmaMultiply S x y w)

include d nz ew ex ey hu hv hq hs hvq huq ht hc in
theorem sectionRatioBase (M : B → B → F) (t : Fin 3 → B)
    (lift : ∀ i, ∃ z, π z = ι (t i))
    (hm : ∀ a b, validPair {0} a b → ∀ r s, π r = ι a → π s = ι b →
      σ (M a b) = ζ (r+s) - ζ r - ζ s) :
    ratioBase M q u v t (sectionFactor p κ W hW u v : F) := by
  intro i _ ha hb he hf
  obtain ⟨z,ez⟩ := lift i
  have eq : π (w-z) = ι (q-t i) := by rw [map_sub,ew,ez,map_sub]
  refine sigmaFour_descent σ d w x y (nz u x ex hu) (nz v y ey hv) (nz q w ew hq)
    (nz _ _ (by rw [map_add,ex,ey,map_add]) hs)
    (nz _ _ (by rw [map_add,ey,ew,map_add]) hvq)
    (nz _ _ (by rw [map_add,ex,ew,map_add]) huq)
    (nz _ _ (by simp only [map_add,ex,ey,ew]) ht) _ hc z _ _ _ _
    (hm _ _ ha z _ ez eq) (hm _ _ hb x z ex ez) (hm _ _ he y _ ey eq) ?_
  exact hm _ _ hf (x+z) (y+w-z) (by rw [map_add,ex,ez,map_add])
    (by rw [add_sub_assoc,map_add,ey,eq,map_add])

include d nz ew ex ey hu hv hq hs hvq huq ht hc in
theorem sectionRatioProduct (P : B → F)
    (hp : ∀ a z, π z = ι a → a ≠ 0 → σ (P a) = X z)
    (hu' : -u+q ≠ 0) (hv' : -v+q ≠ 0) (ht' : -(u+v)+q ≠ 0)
    (hb : σ (sectionFactor p κ W hW (-u) (-v) : F) = sigmaMultiply S (-x) (-y) w) :
    (sectionFactor p κ W hW u v : F) * (sectionFactor p κ W hW (-u) (-v) : F) =
      (P q-P (u+v))/((P q-P u)*(P q-P v)) := by
  exact sigmaProduct_descent σ d w x y (nz u x ex hu) (nz v y ey hv) (nz q w ew hq)
    (nz _ _ (by rw [map_add,ex,ey,map_add]) hs)
    (nz _ _ (by rw [map_add,ey,ew,map_add]) hvq)
    (nz _ _ (by rw [map_add,ex,ew,map_add]) huq)
    (nz _ _ (by simp only [map_add,ex,ey,ew]) ht) _ hc
    (nz _ _ (by simp only [map_add,map_neg,ex,ew]) hu')
    (nz _ _ (by simp only [map_add,map_neg,ey,ew]) hv')
    (nz _ _ (by simp only [map_add,map_neg,ex,ey,ew]) ht') _ _ _ _ _ hb
    (hp q w ew hq) (hp u x ex hu) (hp v y ey hv)
    (hp _ _ (by rw [map_add,ex,ey,map_add]) hs)

#print axioms ratioBase.map
#print axioms sectionRatioBase
#print axioms sectionRatioProduct
end Q484.Height.MarkedUnit
