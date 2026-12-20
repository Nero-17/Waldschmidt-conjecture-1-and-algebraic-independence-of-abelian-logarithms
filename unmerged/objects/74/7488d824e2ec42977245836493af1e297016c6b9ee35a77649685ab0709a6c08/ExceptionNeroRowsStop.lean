import Q484.Crystal.ExceptionNeroRows

namespace Q484.Crystal
open Filter Q484.General Q484.Scales Q484.Stopping Q484.MixedSlots Q484.Main
open scoped Classical

theorem exceptionNeroRowsStop {κ θ : Type} [Fintype κ] [DecidableEq κ]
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
    (A : ((Fin k → κ) → ℂ) →L[ℂ] ((Fin k → κ) → ℂ))
    (ha : ∀ i, IsAlgebraic ℚ (A h i))
    (x : θ → ℂ) (a : ℂ) (hne : a ≠ 0)
    (action : ∀ v, (tensorMatrix k (T.map
      (MvPolynomial.eval₂Hom (Rat.castHom ℂ) x))).mulVec v = a • A v) :
    ∀ᶠ n in atTop, A h ∈ equationSpace ℂ
      (stageSystem h G d (level b d) (cutoff b) (R n) (j (R n))) := by
  filter_upwards [stop, hr.eventually (exceptionNeroRows hb size sel A ha)] with n hs rows
  refine rows ?_ hs.2.2.2.1
  intro v hv
  have hv' := hs.2.2.2.2.2.1 v hv x
  rw [action] at hv'
  have hin := (equationSpace ℂ
    (stageSystem h G d (level b d) (cutoff b) (R n) (j (R n)))).smul_mem a⁻¹ hv'
  rwa [inv_smul_smul₀ hne] at hin

#print axioms exceptionNeroRowsStop
end Q484.Crystal
