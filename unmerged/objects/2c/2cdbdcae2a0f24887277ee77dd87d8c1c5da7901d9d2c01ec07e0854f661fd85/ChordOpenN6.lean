import Q484.Unnumbered.OmegaSectionsN6
import Q484.Unnumbered.GenericTranslateN6
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry
noncomputable section
set_option maxHeartbeats 1600000
def chordCleared {K : Type} [CommRing K] (P Q R : Fin 3 → K) : Prop :=
  let D := P 0 * Q 2 - Q 0 * P 2
  let N := P 1 * Q 2 - Q 1 * P 2
  N^2 * P 2 * Q 2 * R 2 =
    D^2 * (P 0 * Q 2 * R 2 + Q 0 * P 2 * R 2 + R 0 * P 2 * Q 2) ∧
  D * (P 1 * R 2 + R 1 * P 2) = N * (P 0 * R 2 - R 0 * P 2)

theorem chord_open {X : Scheme.{0}} [IsIntegral X] {F K : Type} [Field F] [Field K]
    (y : Spec (.of F) ⟶ X) (hy : y (⊥ : PrimeSpectrum F) = genericPoint X)
    (g : X ⟶ X) (U V : X.Opens) (h : V ≤ g ⁻¹ᵁ U)
    (P Q : Fin 3 → Γ(X,V)) (R : Fin 3 → Γ(X,U))
    (hv : y (⊥ : PrimeSpectrum F) ∈ V)
    (eq : chordCleared (fun i => sectionValue V (P i) y hv)
      (fun i => sectionValue V (Q i) y hv)
      (fun i => sectionValue U (R i) (y ≫ g) (h hv)))
    (x : Spec (.of K) ⟶ X) (hx : x (⊥ : PrimeSpectrum K) ∈ V) :
    chordCleared (fun i => sectionValue V (P i) x hx)
      (fun i => sectionValue V (Q i) x hx)
      (fun i => sectionValue U (R i) (x ≫ g) (h hx)) := by
  let S := fun i => g.appLE U V h (R i)
  have ec : chordCleared P Q S := by
    have er : (fun i => sectionValue U (R i) (y ≫ g) (h hv)) =
        (fun i => sectionValue V (S i) y hv) := funext fun i =>
      (sectionValue_pullLE g U V h (R i) y hv).symm
    rw [er] at eq
    unfold chordCleared
    dsimp only
    constructor
    · apply generic_section_injective y hy V hv
      simpa only [sectionValue, S, map_mul, map_sub, map_add, map_pow] using eq.1
    · apply generic_section_injective y hy V hv
      simpa only [sectionValue, S, map_mul, map_sub, map_add, map_pow] using eq.2
  have er : (fun i => sectionValue U (R i) (x ≫ g) (h hx)) =
      (fun i => sectionValue V (S i) x hx) := funext fun i =>
    (sectionValue_pullLE g U V h (R i) x hx).symm
  rw [er]
  have ev (a b : Γ(X,V)) (hab : a = b) : sectionValue V a x hx = sectionValue V b x hx :=
    congrArg (fun s => sectionValue V s x hx) hab
  constructor
  · simpa only [sectionValue, S, map_mul, map_sub, map_add, map_pow] using ev _ _ ec.1
  · simpa only [sectionValue, S, map_mul, map_sub, map_add, map_pow] using ev _ _ ec.2

theorem chord_affine {K : Type} [Field K] (P Q R : Fin 3 → K)
    (hp : P 2 ≠ 0) (hq : Q 2 ≠ 0) (hr : R 2 ≠ 0)
    (hd : P 0 * Q 2 - Q 0 * P 2 ≠ 0) :
    chordCleared P Q R ↔
    let m := (P 1 * Q 2 - Q 1 * P 2) / (P 0 * Q 2 - Q 0 * P 2)
    R 0 / R 2 = m^2 - P 0 / P 2 - Q 0 / Q 2 ∧
    R 1 / R 2 = m * (P 0 / P 2 - R 0 / R 2) - P 1 / P 2 := by
  unfold chordCleared
  dsimp only
  generalize hD : P 0 * Q 2 - Q 0 * P 2 = D at hd ⊢
  generalize hN : P 1 * Q 2 - Q 1 * P 2 = N
  constructor
  · rintro ⟨a,b⟩
    constructor
    · field_simp
      linear_combination -a
    · field_simp
      linear_combination b
  · rintro ⟨a,b⟩
    field_simp at a b
    constructor
    · linear_combination -a
    · linear_combination b

#print axioms chord_open
#print axioms chord_affine
end
end Q484.Unnumbered

