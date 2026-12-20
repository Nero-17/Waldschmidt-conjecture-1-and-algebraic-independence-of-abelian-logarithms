import Q484.MixedSlots.RowStage
import Q484.Crystal.ExceptionFourLiouvilleRows
import Q484.MixedSlots.RowEstimate
import Q484.Crystal.ExceptionFourEventualSupport
namespace Q484.MixedSlots
open Q484.General Q484.Scales Q484.Stopping Q484.Main Q484.Crystal Filter MvPolynomial
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {θ : Type} [Fintype θ] [DecidableEq θ] {d₀ : ℕ}
noncomputable def slotSource (k : ℕ) (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ))
    (u : θ → ℂ) : ((Fin k → Fin d₀) → ℂ) →L[ℂ] ((Fin k → Fin d₀) → ℂ) :=
  (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) u))).mulVecLin.toContinuousLinearMap

variable {Λ Z : Type} [Finite Λ] {M C : Λ → Type} [∀ l, Fintype (M l)] [∀ l, Finite (C l)]

theorem slotExactSpan (k : ℕ) (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ))
    (h : (Fin k → Fin d₀) → ℂ) (e : Fin k → Fin d₀)
    (initial : Set ((Fin k → Fin d₀) → ℤ))
    (pool : ℕ → ℕ → Finset ℕ) {b p d : ℕ} (hb : 0 < b)
    (basis : ∀ l, M l → (Fin k → Fin d₀) → ℚ) (v : ∀ l, M l → C l → ℂ)
    (hv : ∀ l, LinearIndependent ℚ (v l))
    (units : ∀ l, ∀ a : C l, ∃ A ∈ Submodule.span ℂ (Set.range (slotSource k T)),
      A h = (fun i => ∑ j, v l j a * (basis l j i : ℂ)))
    (alg : ∀ l j a, IsAlgebraic ℚ (v l j a))
    (sample : Z → (Fin k → Fin d₀) → ℂ)
    (hs : ∀ z, sample z ∈ Submodule.span ℂ
      (Set.range fun t : Σ l, M l => fun i => (basis t.1 t.2 i : ℂ)))
    (j q : ℕ → ℕ)
    (hn : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e h initial k p b d r (j r) (q r) (pool r (j r)))
    (R : ℕ → ℕ) (hR : Tendsto R atTop atTop) :
    let H := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) (R r) (j (R r))
    (∀ᶠ r in atTop, SlotStoppedAt k T h p (stageSize d (level b d (R r)) (j (R r)))
      (Q484.Scales.degree b (R r) (j (R r))) (sampledIndex (H r) (pool (R r) (j (R r))) (q (R r))) initial (H r)) →
    ∀ᶠ r in atTop, ∀ z, sample z ∈ equationSpace ℂ (H r) := by
  intro H stop
  have bits := slotRowStage (P := fun r => pool r (j r)) hb sel
  refine exceptionFourEventualSupport H h (slotSource k T) basis v hv units alg
    (stop.mono fun _ hh => hh.2.2.2.2.2.1) ?_ sample hs
  intro A ha stable
  obtain ⟨N,hN⟩ := exceptionFourLiouvilleRows (h:=h) A ha
  filter_upwards [stable,stop,hR.eventually sel,hR.eventually bits,
    (hn.comp hR).eventually (eventually_ge_atTop N)] with r h₁ h₂ h₃ h₄ h₅
  refine hN h₅ h₁ h₂.2.2.2.1 (fun f hf i => (slotRowBounds h₃ f hf i).trans ?_)
  exact pow_le_pow_right₀ (by norm_num) h₄

#print axioms slotExactSpan
end Q484.MixedSlots
