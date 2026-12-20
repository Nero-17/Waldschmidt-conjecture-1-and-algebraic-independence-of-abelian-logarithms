import Q484.HeightFull.MarkedUnitFiniteDivision
import Q484.HeightFull.MarkedUnitPointWindows

namespace Q484.HeightFull
open Q484.Height.MarkedUnit
open scoped Classical
variable {F G : Type} [Field F] [CharZero F] [AddCommGroup G] {g₂ g₃ : F}

noncomputable def markedPointThreshold (v : AbsoluteValue F ℝ) (B : ℝ) : ℝ :=
  if ∀ u w, v (u+w) ≤ max (v u) (v w) then B else 100*B

theorem markedPointDivision
    (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Fˣ)
    (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (T : Set (markedShort g₂ g₃).Point) (hT : T.Finite) (hneg : ∀ x ∈ T, -x ∈ T)
    (A : (markedShort g₂ g₃).Point) (hA : addOrderOf A = 0) :
    ∃ (a : Fin 4 → (markedShort g₂ g₃).Point)
      (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point)
      (D : Set (markedShort g₂ g₃).Point),
      D.Finite ∧ 0 ∉ D ∧ ∀ (v : AbsoluteValue F ℝ) (B : ℝ), 1 ≤ B →
      v (g₂/4) ≤ B → v g₃ ≤ B → (∀ z ∈ D, v (markedX z) ≤ B) →
      let Bad := fun x : (markedShort g₂ g₃).Point => markedPointBad v (markedPointThreshold v B) x
      ∀ (M H : ℝ), 0 ≤ M → 0 ≤ H →
      (∀ i j k r, |modulus v (sectionConstant p κ W hW
        (a i) (a j) (a k) (d i j k r))| ≤ M) →
      (∀ u w, clears T Bad u → clears T Bad w → clears T Bad (u+w) →
        |modulus v (sectionFactor p κ W hW u w)| ≤ H) →
      ∀ (Y₀ Y : G) (N m : ℕ), 0 < N → m ≤ N → N • Y = m • Y₀ →
      ∃ i j : Fin 4, clears T Bad (p Y₀-a i) ∧ clears T Bad (p Y-a j) ∧
        clears T Bad (a j) ∧
        |modulus v (markedCoordinate p κ W hW Y)| ≤
          |modulus v (sectionUnit p κ (translatedSection W) (translatedSection_proj p W hW)
            (a i) Y₀)| + 2*(M+4*H) +
          |modulus v (sectionFactor p κ W hW (a j) (p Y - a j))| := by
  obtain ⟨a,d,D,hf,hn,works⟩ := finite_window_division p κ W hW T hT hneg A hA
  refine ⟨a,d,D,hf,hn,?_⟩
  intro v B hB hg hc hu Bad
  have pair : (∀ x ∈ D, ¬ Bad x) ∧ (∀ x y, Bad x → Bad y → x-y ∉ D) := by
    unfold Bad markedPointThreshold
    split
    · next ultra => exact markedPointWindowConditions v ultra B hB hg hc D hn hu
    · exact markedPointArchWindowConditions v B hB hg hc D hn hu
  exact works v Bad pair.1 pair.2

#print axioms markedPointDivision
end Q484.HeightFull

