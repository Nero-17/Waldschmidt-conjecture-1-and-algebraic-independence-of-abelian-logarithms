import Q484.HeightFull.MarkedUnitPairLast
import Q484.HeightFull.MarkedUnitFiniteDivision

namespace Q484.Height.MarkedUnit
variable {F G B L : Type} [Field F] [AddCommGroup G] [AddCommGroup B] [NormedField L]
  (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ)
  (W : B → G) (hW : ∀ x, p (W x) = x)
  (τ : F →+* L) (X : B → L) (q : B) (t : Fin 3 → B)

def pairFactorBound (R H : ℝ) : Prop :=
  ∀ u w, pairWindow q t X R u w →
    u ≠ 0 → w ≠ 0 → u+w ≠ 0 → u+w+q ≠ 0 → u+w-q ≠ 0 →
    u+q ≠ 0 → u-q ≠ 0 → w+q ≠ 0 → w-q ≠ 0 →
    |modulus (NumberField.place τ) (sectionFactor p κ W hW u w)| ≤ H

theorem pairDivision (a : Fin 4 → B) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B)
    (R R' M H H' : ℝ) (le : R ≤ R') (hM : 0 ≤ M) (hH : 0 ≤ H)
    (even : ∀ z, X (-z) = X z)
    (fixed : ∀ w ∈ slopeWindow q t, w ≠ 0 → ‖X w‖ ≤ R)
    (law : pairFactorBound p κ W hW τ X q t R H)
    (lastLaw : pairFactorBound p κ W hW τ X q t R' H')
    (constants : ∀ i j k r, |modulus (NumberField.place τ) (sectionConstant p κ W hW
      (a i) (a j) (a k) (d i j k r))| ≤ M)
    (works : let good := clears (↑(slopeWindow q t) : Set B) (fun z => z = 0 ∨ R < ‖X z‖)
      ∀ (M H : ℝ), 0 ≤ M → 0 ≤ H →
      (∀ i j k r, |modulus (NumberField.place τ) (sectionConstant p κ W hW
        (a i) (a j) (a k) (d i j k r))| ≤ M) →
      (∀ u w, good u → good w → good (u+w) →
        |modulus (NumberField.place τ) (sectionFactor p κ W hW u w)| ≤ H) →
      ∀ (Y₀ Y : G) (N m : ℕ), 0 < N → m ≤ N → N • Y = m • Y₀ →
      ∃ i j : Fin 4, good (p Y₀-a i) ∧ good (p Y-a j) ∧ good (a j) ∧
        |modulus (NumberField.place τ) (markedCoordinate p κ W hW Y)| ≤
          |modulus (NumberField.place τ) (sectionUnit p κ (translatedSection W)
            (translatedSection_proj p W hW) (a i) Y₀)| + 2*(M+4*H) +
          |modulus (NumberField.place τ) (sectionFactor p κ W hW (a j) (p Y - a j))|)
    (Y₀ Y : G) (N m : ℕ) (hn : 0 < N) (hm : m ≤ N) (he : N • Y = m • Y₀)
    (hy : p Y ≠ 0) (hp : p Y ≠ q) (hneg : p Y ≠ -q)
    (last : windowAt q t X R' (p Y)) :
    ∃ i : Fin 4, clears ↑(slopeWindow q t) (fun z => z = 0 ∨ R < ‖X z‖) (p Y₀-a i) ∧
      |modulus (NumberField.place τ) (markedCoordinate p κ W hW Y)| ≤
        |modulus (NumberField.place τ) (sectionUnit p κ (translatedSection W)
          (translatedSection_proj p W hW) (a i) Y₀)| + 2*(M+4*H) + H' := by
  let good := clears (↑(slopeWindow q t) : Set B) (fun z => z = 0 ∨ R < ‖X z‖)
  have localLaw (u w : B) (hu : good u) (hw : good w) (hs : good (u+w)) :
      |modulus (NumberField.place τ) (sectionFactor p κ W hW u w)| ≤ H := by
    obtain ⟨win,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := pairClear q t X R u w even fixed hu hw hs
    exact law u w win h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  obtain ⟨i,j,hi,hj,ha,h⟩ := works M H hM hH constants localLaw Y₀ Y N m hn hm he
  have e : a j + (p Y-a j) = p Y := by abel
  obtain ⟨win,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ :=
    pairLast q t X R R' (a j) (p Y-a j) even le fixed ha hj
      (by rwa [e]) (by rwa [e]) (by rwa [e]) (by rwa [e])
  exact ⟨i,hi,h.trans (add_le_add_right (lastLaw _ _ win h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉) _)⟩

#print axioms pairDivision
end Q484.Height.MarkedUnit
