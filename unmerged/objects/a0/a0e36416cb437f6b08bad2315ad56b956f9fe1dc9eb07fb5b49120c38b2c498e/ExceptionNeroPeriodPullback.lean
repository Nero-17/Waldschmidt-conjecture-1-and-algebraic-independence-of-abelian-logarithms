import Q484.Crystal.ExceptionNeroAlgebraicPullback
import Q484.Crystal.ExceptionNeroPeriodStable

namespace Q484.Crystal
open Filter Q484.General Q484.Scales Q484.Stopping Q484.MixedSlots Q484.Main
open scoped Classical
open MvPolynomial
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem exceptionNeroPeriodPullback {κ θ I L : Type} [Fintype I] [Fintype κ] [DecidableEq κ]
    [Fintype θ] [DecidableEq θ] {k p b d : ℕ}
    {e : Fin k → κ} {h : (Fin k → κ) → ℂ} {G : Set ((Fin k → κ) → ℤ)}
    {j q R D m : ℕ → ℕ} {P : ℕ → Finset ℕ}
    {T : Matrix κ κ (MvPolynomial θ ℚ)} (hb : 0 < b)
    (size : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e h G k p b d r (j r) (q r) (P r))
    (hr : Tendsto R atTop atTop)
    (stop : ∀ᶠ n in atTop, SlotStoppedAt k T h p
      (stageSize d (level b d (R n)) (j (R n))) (D n) (m n) G
      (stageSystem h G d (level b d) (cutoff b) (R n) (j (R n))))
    (u : I → ℕ) (U : I → M₂) (hu : ∀ i, (U i).det ≠ 0) (B : L → I → M₂)
    {J : Type} [Fintype J] (coef : κ → κ → J → ℂ) (label : κ → κ → J → L)
    (x y : κ → κ → J → ∀ i, Fin (u i) → Fin 2)
    (realize : ∀ z : I × Fin 5 → ℂ, ∃ t : θ → ℂ, ∀ r s,
      (T.map (eval₂Hom (Rat.castHom ℂ) t)) r s =
        ∑ j, coef r s j * ∏ i, tensorMatrix (u i)
          (B (label r s j) i * fiveShears (fun b => z (i,b)) * (B (label r s j) i)⁻¹)
          (x r s j i) (y r s j i))     :
    let M := (Matrix.of fun r s =>
      ∑ j, coef r s j * ∏ i, tensorMatrix (u i)
        (B (label r s j) i * (U i)⁻¹ * (B (label r s j) i)⁻¹)
        (x r s j i) (y r s j i))
    ∀ (C : Matrix κ κ ℂ) (v : (Fin k → κ) → ℂ),
      h = (tensorMatrix k C).mulVec v →
      (∀ r s, IsAlgebraic ℚ ((M * C) r s)) →
      (∀ i, IsAlgebraic ℚ (v i)) →
      ∀ᶠ n in atTop, (tensorMatrix k M).mulVec h ∈ equationSpace ℂ
        (stageSystem h G d (level b d) (cutoff b) (R n) (j (R n))) := by
  intro M C v sample coeff alg
  exact exceptionNeroPeriodRows hb size sel hr stop u U hu B coef label x y realize
    (exceptionNeroAlgebraicPullback M C v h sample coeff alg)

#print axioms exceptionNeroPeriodPullback
end Q484.Crystal
