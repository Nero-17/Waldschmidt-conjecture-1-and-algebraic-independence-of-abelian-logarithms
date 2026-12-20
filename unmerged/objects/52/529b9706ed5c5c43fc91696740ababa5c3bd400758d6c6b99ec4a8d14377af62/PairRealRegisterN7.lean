import Q484.JointCrystal.PairPureRegisterN7
import Q484.JointCrystal.PairActiveModeN7
import Q484.JointCrystal.PairWindowLettersN7
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.General Q484.CrystalFull Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {β K : Type} [Field K] [NumberField K] {r : ℕ}
    [Fintype β] [DecidableEq β]
    {d N k : ℕ} [NeZero N]

    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I]
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (ρ : Γ →* CoordinateAut (Q484.CrystalFull.Letter I) N)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "P₁" => ↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin (2*r)) → β))
local notation "S₁" => allSelections (Fin (2*r)) (β × Fin d)
local notation "ι₀" => (Fin (2*r) → Q484.CrystalFull.Letter I)
open Q484.MovingCompare Q484.CompareFull
theorem pairRealRegisterN7 (m J : ℕ) (S₀ : AddSubgroup (((Fin (2*r)) → Q484.CrystalFull.Letter I) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin (2*r)) × β × Fin d)
    (J₀ side : ℕ) (x P Wmax : ℝ)
    (ψ : Γ → K →+* ℂ)
    (m₀ : ℕ) (U : BoundedFrequency d m₀ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K) :
    ∀ χ₀ : G → G →* Kˣ, Function.Injective χ₀ → (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) →
    ∃ w : ↥(allSelections (Fin (2*r)) (β × Fin d)) → P₁ ⊕ ((Fin (2*r)) → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin (2*r)) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates (2*r) (manyDirection I ℂ ∘ h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin (2*r)) × β => χ₀
    let Q₀ := fun _ : (Fin (2*r)) × β => fun x : G => x.toAdd
    let A := letterBlocks P₀ F₁ m J J₀ (pairWindowLetterN7 e) pairWindowSignN7 (pairWindowBlocksN7 e U) w χ ζ Q₀
    let M₀ := fun _ : Fin (2*r) => M₁
    let direction := pureCoordinates (2*r) (manyDirection I ℂ ∘ h)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : Γ,
    let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) (2*r) (ρ g₀)).toAddEquiv.toAddMonoidHom
    ∃ κ : (ZMod N)ˣ, ψ g₀ ζ = ZMod.stdAddChar κ.val ∧
    ψ g₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val ∧
    ∃ p : Subtype P₀ ≃ Subtype (allowedLabels β (Sg.map e₀ : Set _)),
      (∀ l, (p l).val = globalRelabel κ ((manyNodeBoxMatrix N h (ρ g₀)).val) l.val) ∧
    let qG := fun _ : Fin (2*r) × β => curveBoxDual (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ
    let hqG := fun _ : Fin (2*r) × β => curveBoxDual_bijective (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ
    ∀ (bad L : ℕ) (mass B ε : ℝ),
    bad * R ^ 8 ≤ Fintype.card G →
    4 * R^3 * Fintype.card (Fin (2*r) × β) ≤ R^8 →
    0 < side → side ≤ N → 4 * R^3 * (4*k*L) ≤ side →
    0 ≤ Wmax → mass ^ Fintype.card (Fin (2*r) × β) ≤ Wmax → 0 ≤ B → 0 ≤ ε →
    (Fintype.card (Fin (2*r) × β) : ℝ) * ε * (B + ε)^(Fintype.card (Fin (2*r) × β) - 1) ≤ tol →
    1 ≤ mass → 1 ≤ B →
    (∀ a : Fin (2*r) × β, ∀ u : BoundedFrequency d m₀,
      ∃ c : (Fin d → ℤ) → ℂ, (∑ u ∈ retainedModes d L, ‖c u‖) ≤ mass ∧
        let T := fourierRegister (ψ g₀) J₀ (χ a) (qG a) (hqG a) (M₀ a.1) L c
        (∀ i j, ‖T i j‖ ≤ B) ∧
        ∃ H E, (U u).map (ψ g₀) = T + H + E ∧ H.rank ≤ bad * (jetIndices d J₀).card ∧
          ∀ i j, ‖E i j‖ ≤ ε) →
    BoxFiber (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h) Sg pairWindowSignN7 P₀ (ψ g₀) A (fun l => boundedLetter m₀ l.2) M₀ direction side R tol Wmax := by
  intro χ₀ hinj hχ
  obtain ⟨w,hw,hden,hall,H⟩ :=
    pairPureRegisterN7 h ρ M₁ m J S₀ τ₀ ζ hζ h₀ e (pairWindowLetterN7 e)
      (fun l => boundedLetter m₀ l.2) pairWindowSignN7 (pairWindowRightN7 e m₀)
      J₀ side x P Wmax ψ (pairWindowBlocksN7 e U) χ₀ hinj hχ
  refine ⟨w,hw,hden,hall,?_⟩
  intro e₀ P₀ χ Q₀ A M₀ direction R tol g₀ Sg
  obtain ⟨κ,hζ',he,p,hp,run⟩ := H g₀
  refine ⟨κ,hζ',he,p,hp,?_⟩
  intro qG hqG bad L mass B ε hbad hr hside hs hb hw hm hB hε hδ hm1 hB1 data
  refine run bad L mass B ε hbad hr hside hs hb hw hm hB hε hδ ?_
  intro l hl f hf a
  obtain ⟨pick,z,hz,ha⟩ := pairWindowLettersN7 e U l hl f hf
  rw [ha a, jointFactors]
  by_cases sel : a.2 = (pick a.1).1
  · rw [if_pos sel]
    exact data a (activeFrequency e pick z a)
  rw [if_neg sel]
  let c := fun t : Fin d → ℤ => if t = 0 then (1 : ℂ) else 0
  have hc : (∑ t ∈ retainedModes d L, ‖c t‖) ≤ mass := by
    rw [Finset.sum_eq_single_of_mem 0 (pairZeroModeN7 d L)]
    · simpa [c] using hm1
    · intro t _ ht
      simp [c,ht]
  have hreg : fourierRegister (ψ g₀) J₀ (χ a) (qG a) (hqG a) (M₀ a.1) L c = 1 := by
    rw [← inactiveIdeal e (ψ g₀) χ qG hqG (fun r => M₀ r.1) pick z (fun _ => hinj)
      (fun _ => curveBoxDual_mul (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ)
      (fun _ => hχ) a sel J₀]
    unfold fourierRegister
    rw [Finset.sum_eq_single_of_mem 0 (pairZeroModeN7 d L)]
    · simp only [c, eq_self_iff_true, if_true, one_smul, fourierRegisterMode, globalShiftIdeal,
        Pi.zero_apply, activeFrequency_off e pick z a sel, Int.cast_zero, neg_zero]
    · intro t _ ht
      simp [c,ht]
  refine ⟨c,hc,?_⟩
  dsimp only
  rw [hreg]
  refine ⟨?_,0,0,?_,by simp,fun i j => by simpa using hε⟩
  · intro i j
    by_cases hij : i = j
    · simpa [Matrix.one_apply,hij] using hB1
    · simpa [Matrix.one_apply,hij] using hB
  · ext i j : 1
    simp [Matrix.one_apply]
end Q484.JointCrystal

#print axioms Q484.JointCrystal.pairRealRegisterN7

