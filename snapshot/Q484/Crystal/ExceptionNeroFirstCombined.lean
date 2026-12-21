import Q484.Crystal.ExceptionNeroGateMove
import Q484.Crystal.ExceptionNeroFirstRealization
import Q484.Crystal.ExceptionNeroFirstInside
import Q484.Crystal.ExceptionNeroFirstStart
import Q484.MixedSlots.ThreeGridReceiveShearsN6

namespace Q484.Crystal.NeroFirstCopy
open Filter Q484.General Q484.Scales Q484.Stopping Q484.MixedSlots Q484.Main MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem firstCombined {θ I J H L E : Type} [Fintype I] [Fintype J] [Fintype H]
    [Field L] [NumberField L] [Algebra L ℂ] [Field E]
    [Fintype θ] [DecidableEq θ] {k d₀ p b d : ℕ}
    {mark : Fin k → Fin d₀} {h : (Fin k → Fin d₀) → ℂ}
    {G : Set ((Fin k → Fin d₀) → ℤ)}
    {T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ)} (hb : 0 < b)
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d₀)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) L)
    (C : I × Fin 4 → M₂) (inv : ∀ l, (B l).map (algebraMap L ℂ) * C l = 1)
    (realize : firstRealization w first e (fun l => (B l).map (algebraMap L ℂ)) T)
    (δ : ℂ) (hd : δ ≠ 0) (U : I → M₂) (hu : ∀ i, (U i).det = δ)
    (β : H → ℂ) (ind : LinearIndependent L β) (alg : ∀ r, IsAlgebraic ℚ (β r))
    (V : H → J × (Fin k → Fin 2) → L)
    (gen : ∀ W : Submodule L (J × (Fin k → Fin 2) → L), (∀ r, V r ∈ W) →
      (∀ (g : I → NeroSL L) x, x ∈ W → firstAct w (fun i => (g i).val) x ∈ W) →
        ∀ i, Pi.single i 1 ∈ W)
    (source : h = firstA w first (fun l => (B l).map (algebraMap L ℂ)) e
      (firstAct w U (∑ r, β r • gateIota L _ (V r))))
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) E) (σ : E →+* ℂ)
    (u : J × (Fin k → Fin 2) → E) (c : ℂ) (D₀ : Label I J → M₂)
    {j q R D m : ℕ → ℕ} {P : ℕ → Finset ℕ}
    (size : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt mark h G k p b d r (j r) (q r) (P r))
    (hr : Tendsto R atTop atTop)
    (stop : ∀ᶠ n in atTop, SlotStoppedAt k T h p
      (stageSize d (level b d (R n)) (j (R n))) (D n) (m n) G
      (stageSystem h G d (level b d) (cutoff b) (R n) (j (R n)))) :
    ∀ᶠ n in atTop, ∀ z, slotPolynomialSample k (receivePolynomial e (receiveShears E))
      (firstA w first A₀ e u) σ (receiveMatrix e c D₀) z ∈ equationSpace ℂ
      (stageSystem h G d (level b d) (cutoff b) (R n) (j (R n))) := by
  let R₀ := fun l => (B l).map (algebraMap L ℂ)
  have shift := firstPeriodShift w first e R₀ T realize δ hd U hu
    (∑ r, β r • gateIota L _ (V r))
  rw [← source] at shift
  have start : ∀ t, ¬ selected w first e t → firstA w first A₀ e u t = 0 :=
    rightInput_off w first e (fun j => (localTensor w A₀ j).mulVec (fun b => u (j,b)))
  have inside := firstInside w first e R₀ C inv (receivePolynomial e (receiveShears E))
    (firstA w first A₀ e u) σ start c D₀ (fun z => ⟨_, receiveShears_map E e σ z⟩)
  exact exceptionNeroGateMove hb size sel hr stop (gateIota L _) (firstA w first R₀ e)
    (firstA w first B e) (firstA_coh w first B e) β ind alg V shift
    (fun (g : I → NeroSL L) => firstAct w (fun i => (g i).val)) gen
    (firstOrbit (L := L) w first e R₀ T realize) (fun _ _ => rfl)
    _ _ σ _ inside

#print axioms firstCombined
end Q484.Crystal.NeroFirstCopy
