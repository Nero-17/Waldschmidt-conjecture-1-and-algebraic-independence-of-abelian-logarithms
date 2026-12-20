import Q484.Crystal.ExceptionNeroRowsStop
import Q484.Crystal.ExceptionNeroPeriodCommon

namespace Q484.Crystal
open Filter Q484.General Q484.Scales Q484.Stopping Q484.MixedSlots Q484.Main
open scoped Classical

open MvPolynomial
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem exceptionNeroPeriodPre {κ θ I : Type} [Fintype κ] [DecidableEq κ]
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
    (δ : ℂ) (hd : δ ≠ 0) (U : I → M₂) (hu : ∀ i, (U i).det = δ)
    (used : Set κ) (tag : κ → I) (B : κ → M₂)
    (coef : κ → κ → ℂ) (row col : κ → Fin 2)
    (realize : ∀ z : I × Fin 5 → ℂ, ∃ t : θ → ℂ, ∀ s ∈ used, ∀ r,
      (T.map (eval₂Hom (Rat.castHom ℂ) t)) r s =
        coef r s * (B s * fiveShears (fun j => z (tag s,j)) * (B s)⁻¹) (row r) (col s))
    (N C : Matrix κ κ ℂ)
    (inv : ∀ s ∈ used, ∀ r, N r s =
      coef r s * (B s * (U (tag s))⁻¹ * (B s)⁻¹) (row r) (col s))
    (supp : ∀ j, j ∉ used → ∀ s, C j s = 0)
    (v h₀ : (Fin k → κ) → ℂ) (sample : h = (tensorMatrix k C).mulVec v)
    (pull : (tensorMatrix k (N * C)).mulVec v = h₀)
    (alg : ∀ i, IsAlgebraic ℚ (h₀ i)) :
    ∀ᶠ n in atTop, h₀ ∈ equationSpace ℂ
      (stageSystem h G d (level b d) (cutoff b) (R n) (j (R n))) := by
  obtain ⟨a,t,M,_,hn,_,agree,act⟩ :=
    exceptionNeroPeriodCommon k T δ hd U hu used tag B coef row col realize
  have eq := exceptionNeroPeriodUsed used M N C
    (fun s hs r => (agree s hs r).trans (inv s hs r).symm) supp
  let A := (tensorMatrix k M).mulVecLin.toContinuousLinearMap
  have recover : A h = h₀ := by
    change (tensorMatrix k M).mulVec h = h₀
    rw [sample, Matrix.mulVec_mulVec, ← tensorMatrix_mul, eq, pull]
  have ha : ∀ i, IsAlgebraic ℚ (A h i) := by rw [recover]; exact alg
  have mem := exceptionNeroRowsStop hb size sel hr stop A ha t (a^k) hn act
  rwa [recover] at mem

#print axioms exceptionNeroPeriodPre
end Q484.Crystal
