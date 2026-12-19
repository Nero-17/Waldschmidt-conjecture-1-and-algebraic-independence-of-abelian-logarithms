import Q484.Crystal.ExceptionNeroFirstCombined
import Q484.Crystal.ExceptionNeroFirstExchange
import Q484.Crystal.ExceptionNeroRealizationSource
import Q484.Main.SelectedSequence

namespace Q484.Crystal.NeroFirstCopy
open Filter Q484.General Q484.Scales Q484.Stopping Q484.MixedSlots Q484.Main
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem firstSpan {I J H L E : Type} [Fintype I] [Fintype J] [Fintype H]
    [Field L] [NumberField L] [Algebra L ℂ] [Field E] {k d₀ p b d : ℕ}
    (mark : Fin k → Fin d₀) (G : Set ((Fin k → Fin d₀) → ℤ))
    (pool : ℕ → ℕ → Finset ℕ) (hb : 0 < b)
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d₀)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ) (hB : ∀ l, (B l).det ≠ 0)
    (δ : ℂ) (hd : δ ≠ 0) (U : I → M₂) (hu : ∀ i, (U i).det = δ)
    (β : H → ℂ) (ind : LinearIndependent L β) (alg : ∀ r, IsAlgebraic ℚ (β r))
    (V : H → J × (Fin k → Fin 2) → L)
    (gen : ∀ W : Submodule L (J × (Fin k → Fin 2) → L), (∀ r, V r ∈ W) →
      (∀ (g : I → NeroSL L) x, x ∈ W → firstAct w (fun i => (g i).val) x ∈ W) →
        ∀ i, Pi.single i 1 ∈ W)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) E) (σ : E →+* ℂ)
    (u : J × (Fin k → Fin 2) → E) (hw : ∀ i, σ (u i) = exceptionNeroWeighted V β i)
    (S : I × Fin 4 → M₂)
    (hx : ∀ l, S l * (A₀ l).map σ = (B l).map (Rat.castHom ℂ) * U l.1)
    (c : ℂ) (D₀ : Label I J → M₂) :
    let h := (Q484.Tensor.tensorMatrix k (physical w first S e)).mulVec (σ ∘ firstA w first A₀ e u)
    ∀ (j q : ℕ → ℕ),
      Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop →
      (∀ᶠ r in atTop, DenseSelectedAt mark h G k p b d r (j r) (q r) (pool r (j r))) →
      ∀ R : ℕ → ℕ, Tendsto R atTop atTop →
      let F := fun r => stageSystem h G d (level b d) (cutoff b) (R r) (j (R r))
      (∀ᶠ r in atTop, SlotStoppedAt k (sourceT w first e B) h p (stageSize d (level b d (R r)) (j (R r)))
        (degree b (R r) (j (R r))) (sampledIndex (F r) (pool (R r) (j (R r))) (q (R r))) G (F r)) →
      ∀ᶠ r in atTop, ∀ z, slotPolynomialSample k (receivePolynomial e (receiveShears E))
        (firstA w first A₀ e u) σ (receiveMatrix e c D₀) z ∈ equationSpace ℂ (F r) := by
  intro h j q size sel R hr F stop
  let B' := fun l => (B l).map (Rat.castHom L)
  have eq : (fun l => (B' l).map (algebraMap L ℂ)) =
      (fun l => (B l).map (Rat.castHom ℂ)) := by
    funext l
    ext i j
    simp [B']
  have inv : ∀ l, (B' l).map (algebraMap L ℂ) * ((B l)⁻¹).map (Rat.castHom ℂ) = 1 := by
    intro l
    rw [congrFun eq l, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hB l)), Matrix.map_one] <;> simp
  have realize := sourceRealization w first e B hB
  rw [← eq] at realize
  have src := firstStart_exchange w first (fun l => (B l).map (Rat.castHom ℂ)) e A₀ σ u V β hw S U hx
  rw [← eq] at src
  exact firstCombined (T := sourceT w first e B) (P := fun r => pool r (j r))
    (D := fun r => degree b (R r) (j (R r)))
    (m := fun r => sampledIndex (F r) (pool (R r) (j (R r))) (q (R r)))
    hb w first e B' _ inv realize δ hd U hu β ind alg V gen src A₀ σ u c D₀ size sel hr stop

#print axioms firstSpan
end Q484.Crystal.NeroFirstCopy
