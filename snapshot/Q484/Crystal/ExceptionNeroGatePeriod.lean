import Q484.Crystal.ExceptionNeroGateRows
import Q484.Crystal.ExceptionNeroPeriodPre

namespace Q484.Crystal
open Filter Q484.General Q484.Scales Q484.Stopping Q484.MixedSlots Q484.Main
open scoped Classical

open MvPolynomial
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem exceptionNeroGatePeriod {κ θ I : Type} [Fintype κ] [DecidableEq κ]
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
    (v : (Fin k → κ) → ℂ) (sample : h = (tensorMatrix k C).mulVec v)
    {L X J : Type} [Field L] [NumberField L] [Algebra L ℂ] [Fintype J]
    (ι : (X → L) →ₗ[L] (X → ℂ))
    (A : (X → ℂ) →ₗ[ℂ] ((Fin k → κ) → ℂ))
    (a : (X → L) →ₗ[L] ((Fin k → κ) → L))
    (coh : ∀ x i, A (ι x) i = algebraMap L ℂ (a x i))
    (β : J → ℂ) (ind : LinearIndependent L β)
    (alg : ∀ r, IsAlgebraic ℚ (β r)) (V : J → X → L)
    (pull : (tensorMatrix k (N * C)).mulVec v = A (∑ r, β r • ι (V r))) :
    ∀ᶠ n in atTop, ∀ r, A (ι (V r)) ∈ equationSpace ℂ
      (stageSystem h G d (level b d) (cutoff b) (R n) (j (R n))) := by
  have ha (i : Fin k → κ) : IsAlgebraic ℚ (A (∑ r, β r • ι (V r)) i) := by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coh]
    apply mem_algebraicClosure_iff.mp
    apply (algebraicClosure ℚ ℂ).sum_mem
    intro r _
    apply (algebraicClosure ℚ ℂ).mul_mem (mem_algebraicClosure_iff.mpr (alg r))
    apply mem_algebraicClosure_iff.mpr
    exact IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ L ℂ)
      (Algebra.IsAlgebraic.isAlgebraic (a (V r) i))
  have mem := exceptionNeroPeriodPre hb size sel hr stop δ hd U hu used tag B coef row col
    realize N C inv supp v _ sample pull ha
  exact mem.mono fun n hn => exceptionNeroGateRows ι _ A a coh β ind V hn

#print axioms exceptionNeroGatePeriod
end Q484.Crystal
