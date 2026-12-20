import Q484.HeightFull.MarkedUnitRatioMap

namespace Q484.Height.MarkedUnit
open Q484.HeightGrid
variable {G B C F : Type} [AddCommGroup G] [AddCommGroup B] [AddCommGroup C] [Field F]

theorem sectionRatioTriple
    (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ) (W : B → G) (hW : ∀ x, p (W x) = x)
    (σ : F →+* ℂ) {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    (ι : B →+ C) (π : ℂ →+ C) (nz : ∀ a z, π z = ι a → a ≠ 0 → S z ≠ 0)
    (lift : ∀ a, ∃ z, π z = ι a)
    (P : B → F) (M : B → B → F) (q : B) (t : Fin 3 → B) (hq : q ≠ 0)
    (hp : ∀ a z, π z = ι a → a ≠ 0 → σ (P a) = X z)
    (hm : ∀ a b, validPair {0} a b → ∀ r s, π r = ι a → π s = ι b →
      σ (M a b) = ζ (r+s) - ζ r - ζ s)
    (hc : ∀ a b, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a+q ≠ 0 → b+q ≠ 0 → a+b+q ≠ 0 →
      ∀ w x y, π w = ι q → π x = ι a → π y = ι b →
      σ (sectionFactor p κ W hW a b : F) = sigmaMultiply S x y w)
    (u v : B) (hu : u ≠ 0) (hv : v ≠ 0) (hs : u+v ≠ 0)
    (ht : u+v+q ≠ 0) (ht' : u+v-q ≠ 0)
    (huq : u+q ≠ 0) (hu' : u-q ≠ 0) (hvq : v+q ≠ 0) (hv' : v-q ≠ 0) :
    ratioBase M q u v t (sectionFactor p κ W hW u v : F) ∧
    ratioBase M q (-u) (-v) t (sectionFactor p κ W hW (-u) (-v) : F) ∧
    (sectionFactor p κ W hW u v : F) * (sectionFactor p κ W hW (-u) (-v) : F) =
      (P q-P (u+v))/((P q-P u)*(P q-P v)) := by
  obtain ⟨w,ew⟩ := lift q
  obtain ⟨x,ex⟩ := lift u
  obtain ⟨y,ey⟩ := lift v
  have rev (a : B) (h : a-q ≠ 0) : -a+q ≠ 0 := by
    rw [show -a+q = -(a-q) by abel]
    exact neg_ne_zero.mpr h
  have sx : π (-x) = ι (-u) := by rw [map_neg,ex,map_neg]
  have sy : π (-y) = ι (-v) := by rw [map_neg,ey,map_neg]
  have s₀ : -u + -v ≠ 0 := by rw [← neg_add]; exact neg_ne_zero.mpr hs
  have s₁ : -u + -v + q ≠ 0 := by rw [← neg_add]; exact rev _ ht'
  have f := hc u v hu hv hs huq hvq ht w x y ew ex ey
  have b := hc (-u) (-v) (neg_ne_zero.mpr hu) (neg_ne_zero.mpr hv) s₀
    (rev _ hu') (rev _ hv') s₁ w (-x) (-y) ew sx sy
  exact ⟨sectionRatioBase p κ W hW σ d ι π nz q u v w x y ew ex ey hu hv hq hs
      hvq huq ht f M t (fun i => lift (t i)) hm,
    sectionRatioBase p κ W hW σ d ι π nz q (-u) (-v) w (-x) (-y) ew sx sy
      (neg_ne_zero.mpr hu) (neg_ne_zero.mpr hv) hq s₀ (rev _ hv') (rev _ hu') s₁
      b M t (fun i => lift (t i)) hm,
    sectionRatioProduct p κ W hW σ d ι π nz q u v w x y ew ex ey hu hv hq hs
      hvq huq ht f P hp (rev _ hu') (rev _ hv') (rev _ ht') b⟩

#print axioms sectionRatioTriple
end Q484.Height.MarkedUnit
