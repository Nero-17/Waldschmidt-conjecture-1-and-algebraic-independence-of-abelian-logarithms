import Q484.HeightFull.MarkedUnitRechartScale

namespace Q484.Height.MarkedUnit
variable {G B F : Type} [AddCommGroup G] [AddCommGroup B] [Field F]
    (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ)
    (W : B → G) (hW : ∀ x, p (W x) = x)

variable {H C L : Type} [AddCommGroup H] [AddCommGroup C] [Field L]
    (q : H →+ C) (κ' : q.ker ≃+ Additive Lˣ)
    (V : C → H) (hV : ∀ x, q (V x) = x)
    (σ : F →+* L) (f : G →+ H) (g : B →+ C)
    (hκ : ∀ z : p.ker, ∀ w : q.ker, f z.val = w.val →
      Units.map σ.toMonoidHom (κ z).toMul = (κ' w).toMul)
    (hVmap : ∀ x, f (W x) = V (g x))

include hκ hVmap in
theorem map_translatedSectionUnit (a : B) (Y₀ : G) (hproj : g (p Y₀) = q (f Y₀)) :
    Units.map σ.toMonoidHom
      (sectionUnit p κ (translatedSection W) (translatedSection_proj p W hW) a Y₀) =
    sectionUnit q κ' (translatedSection V) (translatedSection_proj q V hV) (g a) (f Y₀) := by
  unfold sectionUnit
  apply hκ
  change f (Y₀ - (W a + W (p Y₀ - a))) =
    f Y₀ - (V (g a) + V (q (f Y₀) - g a))
  rw [map_sub,map_add,hVmap,hVmap,map_sub,hproj]

include hκ hVmap in
theorem map_window_constants (a : Fin 4 → B) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B)
    (Y₀ : G) (hproj : g (p Y₀) = q (f Y₀)) :
    (∀ i, Units.map σ.toMonoidHom
      (sectionUnit p κ (translatedSection W) (translatedSection_proj p W hW) (a i) Y₀) =
      sectionUnit q κ' (translatedSection V) (translatedSection_proj q V hV) (g (a i)) (f Y₀)) ∧
    (∀ i j k r, Units.map σ.toMonoidHom
      (sectionConstant p κ W hW (a i) (a j) (a k) (d i j k r)) =
      sectionConstant q κ' V hV (g (a i)) (g (a j)) (g (a k)) (g (d i j k r))) := by
  exact ⟨fun i => map_translatedSectionUnit p κ W hW q κ' V hV σ f g hκ hVmap (a i) Y₀ hproj,
    fun i j k r => map_sectionConstant p κ W hW q κ' V hV σ f g hκ hVmap _ _ _ _⟩

#print axioms map_window_constants
end Q484.Height.MarkedUnit
