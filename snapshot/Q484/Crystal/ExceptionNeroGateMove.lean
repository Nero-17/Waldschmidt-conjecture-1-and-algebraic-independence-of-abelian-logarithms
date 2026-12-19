import Q484.Crystal.ExceptionNeroGateRows
import Q484.Crystal.ExceptionNeroRowsStop
import Q484.MixedSlots.PolynomialH

namespace Q484.Crystal
open Filter Q484.General Q484.Scales Q484.Stopping Q484.MixedSlots Q484.Main
open scoped Classical

open MvPolynomial
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem exceptionNeroGateMove {κ θ : Type} [Fintype κ] [DecidableEq κ]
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
    {L X J : Type} [Field L] [NumberField L] [Algebra L ℂ] [Fintype J]
    (ι : (X → L) →ₗ[L] (X → ℂ))
    (A : (X → ℂ) →ₗ[ℂ] ((Fin k → κ) → ℂ))
    (a : (X → L) →ₗ[L] ((Fin k → κ) → L))
    (coh : ∀ x i, A (ι x) i = algebraMap L ℂ (a x i))
    (β : J → ℂ) (ind : LinearIndependent L β)
    (alg : ∀ r, IsAlgebraic ℚ (β r)) (V : J → X → L)
    (shift : ∃ (t : θ → ℂ) (c : ℂ), c ≠ 0 ∧
      (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) t))).mulVec h =
        c • A (∑ r, β r • ι (V r)))
    [DecidableEq X] {Γ : Type}
    (act : Γ → (X → L) → (X → L))
    (gen : ∀ W : Submodule L (X → L), (∀ r, V r ∈ W) →
      (∀ g x, x ∈ W → act g x ∈ W) → ∀ i : X, Pi.single i 1 ∈ W)
    (arrow : ∀ g, ∃ t : θ → ℂ, ∀ x,
      (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) t))).mulVec (A (ι x)) =
        A (ι (act g x)))
    [Fintype X] (hi : ∀ x i, ι x i = algebraMap L ℂ (x i))
    {Y E : Type} [Field E]
    (K₀ : Matrix κ κ (MvPolynomial Y E)) (e₀ : (Fin k → κ) → E)
    (σ : E →+* ℂ) (D₀ : Matrix κ κ ℂ)
    (inside : ∀ z, slotPolynomialSample k K₀ e₀ σ D₀ z ∈ LinearMap.range A) :
    ∀ᶠ n in atTop, ∀ z, slotPolynomialSample k K₀ e₀ σ D₀ z ∈ equationSpace ℂ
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
  obtain ⟨t,c,hc,ht⟩ := shift
  let M := tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) t))
  let H := c⁻¹ • M.mulVecLin.toContinuousLinearMap
  have recover : H h = A (∑ r, β r • ι (V r)) := by
    change c⁻¹ • M.mulVec h = _
    exact (congrArg (fun y => c⁻¹ • y) ht).trans (inv_smul_smul₀ hc _)
  have algH : ∀ i, IsAlgebraic ℚ (H h i) := by rw [recover]; exact ha
  have action (u : (Fin k → κ) → ℂ) : M.mulVec u = c • H u :=
    (smul_inv_smul₀ hc (M.mulVec u)).symm
  have mem := exceptionNeroRowsStop hb size sel hr stop H algH t c hc action
  rw [recover] at mem
  have rows := mem.mono fun n hn => exceptionNeroGateRows ι _ A a coh β ind V hn
  have cover : ∀ᶠ n in atTop, ∀ i : X, A (ι (Pi.single i 1)) ∈ equationSpace ℂ
      (stageSystem h G d (level b d) (cutoff b) (R n) (j (R n))) := by
    filter_upwards [rows, stop] with n hn hs
    let E := equationSpace ℂ (stageSystem h G d (level b d) (cutoff b) (R n) (j (R n)))
    let W := ((E.comap A).restrictScalars L).comap ι
    have stable (g : Γ) (x : X → L) (hx : x ∈ W) : act g x ∈ W := by
      obtain ⟨t, ht⟩ := arrow g
      change A (ι (act g x)) ∈ E
      rw [← ht x]
      exact hs.2.2.2.2.2.1 (A (ι x)) hx t
    exact gen W hn stable
  filter_upwards [cover] with n hn
  intro z
  obtain ⟨u, hu'⟩ := inside z
  have rep : (∑ i, u i • ι (Pi.single i 1)) = u := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, hi, Pi.single_apply, smul_eq_mul]
    simp [apply_ite (algebraMap L ℂ)]
  rw [← hu', ← rep, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hn i)

#print axioms exceptionNeroGateMove
end Q484.Crystal
