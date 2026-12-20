import Q484.HeightFull.MarkedUnitPointDivision
import Q484.HeightFull.MarkedUnitPointWindows

namespace Q484.HeightFull
open Q484.Height.MarkedUnit
open scoped Classical
variable {F G : Type} [Field F] [CharZero F] [AddCommGroup G] {g₂ g₃ : F}

theorem markedPointFields
    (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Fˣ)
    (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (T : Set (markedShort g₂ g₃).Point) (hT : T.Finite) (hneg : ∀ x ∈ T, -x ∈ T)
    (A : (markedShort g₂ g₃).Point) (hA : addOrderOf A = 0) :
    ∃ (a : Fin 4 → (markedShort g₂ g₃).Point)
      (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point)
      (D : Set (markedShort g₂ g₃).Point),
      D.Finite ∧ 0 ∉ D ∧ ∀ (L : Type) [NormedField L] (τ : F →+* L) (B R : ℝ), (R = 100*B ∨ IsUltrametricDist L ∧ R = B) → 1 ≤ B →
      ‖τ (g₂/4)‖ ≤ B → ‖τ g₃‖ ≤ B → (∀ z ∈ D, ‖τ (markedX z)‖ ≤ B) →
      let Bad := fun x : (markedShort g₂ g₃).Point => markedPointBad (NumberField.place τ) R x
      ∀ (M H : ℝ), 0 ≤ M → 0 ≤ H →
      (∀ i j k r, |modulus (NumberField.place τ) (sectionConstant p κ W hW
        (a i) (a j) (a k) (d i j k r))| ≤ M) →
      (∀ u w, clears T Bad u → clears T Bad w → clears T Bad (u+w) →
        |modulus (NumberField.place τ) (sectionFactor p κ W hW u w)| ≤ H) →
      ∀ (Y₀ Y : G) (N m : ℕ), 0 < N → m ≤ N → N • Y = m • Y₀ →
      ∃ i j : Fin 4, clears T Bad (p Y₀-a i) ∧ clears T Bad (p Y-a j) ∧
        clears T Bad (a j) ∧
        |modulus (NumberField.place τ) (markedCoordinate p κ W hW Y)| ≤
          |modulus (NumberField.place τ) (sectionUnit p κ (translatedSection W) (translatedSection_proj p W hW)
            (a i) Y₀)| + 2*(M+4*H) +
          |modulus (NumberField.place τ) (sectionFactor p κ W hW (a j) (p Y - a j))| := by
  obtain ⟨a,d,D,hf,hn,works⟩ := finite_window_division p κ W hW T hT hneg A hA
  refine ⟨a,d,D,hf,hn,?_⟩
  intro L inst τ B R place hB hg hc hu Bad
  have pair : (∀ x ∈ D, ¬ Bad x) ∧ (∀ x y, Bad x → Bad y → x-y ∉ D) := by
    unfold Bad
    rcases place with rfl | ⟨ultra,rfl⟩
    · exact markedPointArchWindowConditions (NumberField.place τ) B hB hg hc D hn hu
    · have h : ∀ x y, ‖τ (x+y)‖ ≤ max ‖τ x‖ ‖τ y‖ := by
        intro x y
        rw [map_add]
        exact IsUltrametricDist.norm_add_le_max _ _
      exact markedPointWindowConditions (NumberField.place τ) h _ hB hg hc D hn hu
  exact works (NumberField.place τ) Bad pair.1 pair.2

#print axioms markedPointFields
end Q484.HeightFull

