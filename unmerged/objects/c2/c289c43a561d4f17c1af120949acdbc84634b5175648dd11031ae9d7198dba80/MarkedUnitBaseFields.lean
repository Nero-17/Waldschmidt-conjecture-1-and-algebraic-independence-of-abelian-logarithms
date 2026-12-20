import Q484.HeightFull.MarkedUnitPointFields
import Q484.HeightFull.MarkedUnitBaseWindows

namespace Q484.HeightFull
open Q484.Height.MarkedUnit
open scoped Classical
variable {U : Type} [AddCommGroup U]

theorem markedBaseFields (T : Set U) (hT : T.Finite) (hneg : ∀ x ∈ T, -x ∈ T)
    (A : U) (hA : addOrderOf A = 0) :
    ∃ (a : Fin 4 → U) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → U) (D : Set U),
      D.Finite ∧ 0 ∉ D ∧ ∀ (F G : Type) [Field F] [CharZero F] [AddCommGroup G]
      (g₂ g₃ : F) (ι : U →+ (markedShort g₂ g₃).Point), Function.Injective ι →
      ∀ (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Fˣ)
        (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x) (L : Type) [NormedField L] (τ : F →+* L) (B R : ℝ), (R = 100*B ∨ IsUltrametricDist L ∧ R = B) → 1 ≤ B →
      ‖τ (g₂/4)‖ ≤ B → ‖τ g₃‖ ≤ B → (∀ z ∈ ι '' D, ‖τ (markedX z)‖ ≤ B) →
      let Bad := fun x : (markedShort g₂ g₃).Point => markedPointBad (NumberField.place τ) R x
      ∀ (M H : ℝ), 0 ≤ M → 0 ≤ H →
      (∀ i j k r, |modulus (NumberField.place τ) (sectionConstant p κ W hW
        (ι (a i)) (ι (a j)) (ι (a k)) (ι (d i j k r)))| ≤ M) →
      (∀ u w, clears (ι '' T) Bad u → clears (ι '' T) Bad w → clears (ι '' T) Bad (u+w) →
        |modulus (NumberField.place τ) (sectionFactor p κ W hW u w)| ≤ H) →
      ∀ (Y₀ Y : G) (N m : ℕ), 0 < N → m ≤ N → N • Y = m • Y₀ →
      ∃ i j : Fin 4, clears (ι '' T) Bad (p Y₀-ι (a i)) ∧ clears (ι '' T) Bad (p Y-ι (a j)) ∧
        clears (ι '' T) Bad (ι (a j)) ∧
        |modulus (NumberField.place τ) (markedCoordinate p κ W hW Y)| ≤
          |modulus (NumberField.place τ) (sectionUnit p κ (translatedSection W) (translatedSection_proj p W hW)
            (ι (a i)) Y₀)| + 2*(M+4*H) +
          |modulus (NumberField.place τ) (sectionFactor p κ W hW (ι (a j)) (p Y - ι (a j)))| := by
  obtain ⟨a,d,D,hf,hn,works⟩ := base_windows T hT hneg A hA
  refine ⟨a,d,D,hf,hn,?_⟩
  intro F G fld char group g₂ g₃ ι hi p κ W hW
  have hn' : 0 ∉ ι '' D := by
    rintro ⟨z,hz,e⟩
    exact hn ((hi (e.trans (map_zero ι).symm)) ▸ hz)
  intro L inst τ B R place hB hg hc hu Bad
  have pair : (∀ x ∈ ι '' D, ¬ Bad x) ∧ (∀ x y, Bad x → Bad y → x-y ∉ ι '' D) := by
    unfold Bad
    rcases place with rfl | ⟨ultra,rfl⟩
    · exact markedPointArchWindowConditions (NumberField.place τ) B hB hg hc (ι '' D) hn' hu
    · have h : ∀ x y, ‖τ (x+y)‖ ≤ max ‖τ x‖ ‖τ y‖ := by
        intro x y
        rw [map_add]
        exact IsUltrametricDist.norm_add_le_max _ _
      exact markedPointWindowConditions (NumberField.place τ) h _ hB hg hc (ι '' D) hn' hu
  intro M H hM hH constants law Y₀ Y N m hnN hm he
  obtain ⟨pick,centres,away,aux⟩ := works _ ι Bad
    (fun x hx => pair.1 _ ⟨x,hx,rfl⟩) pair.2
  choose c hc' using pick
  exact ⟨c (p Y₀),c (p Y),hc' _,hc' _,centres _,
    window_division_bound p κ W hW (NumberField.place τ) (clears (ι '' T) Bad)
      (fun i => ι (a i)) (c ∘ p) (fun x => hc' (p x))
      (fun i j k r => ι (d i j k r)) away aux M H hM hH constants law Y₀ Y N m hnN hm he⟩

#print axioms markedBaseFields
end Q484.HeightFull
