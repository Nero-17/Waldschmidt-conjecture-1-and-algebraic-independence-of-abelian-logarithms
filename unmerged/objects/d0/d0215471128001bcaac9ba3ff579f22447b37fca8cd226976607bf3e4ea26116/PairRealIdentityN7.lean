import Q484.JointCrystal.PairRealCharacterN7
import Q484.JointCrystal.PairRealSupportN7

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Upper Q484.FourierCut Q484.Smooth Q484.Readout
open Q484.Quant Q484.Mixed Q484.MovingCompare Q484.Height Q484.Arch Q484.General Q484.Stopping
open Q484.CompareFull Matrix
variable {S L F : Type} [Fintype S] [DecidableEq S] [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra L F] {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem pairRealIdentityN7 (h : Fin d ≃ Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Letter S) N)
    (τ : F →ₐ[ℚ] ℂ) (ζ : Fˣ) (hζ : (ζ : F) ^ N = 1)
    (h₀ : τ (ζ : F) = Complex.exp (2 * Real.pi * Complex.I / N)) :
    let R := manyNodeBoxMatrix N h (ρ 1)
    R.val = 1 ∧ pairOrbitPermN7 Multiplicative.toAdd R = Equiv.refl G ∧
    curveBoxDual R.val R.isUnit 1 = (Multiplicative.toAdd : G → Fin d → ZMod N) ∧
    τ (ζ : F) = ZMod.stdAddChar (1 : ZMod N) ∧
    ∃ χ₀ : G → G →* Fˣ, Function.Injective χ₀ ∧
      (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
      (∀ x y : G, χ₀ x y = ζ ^ (dotProduct x.toAdd y.toAdd).val) ∧
      ∀ (y : G) (t : Fin d → ℤ),
        realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N y.toAdd)) t =
          τ (globalShiftChar χ₀ Multiplicative.toAdd Multiplicative.toAdd.bijective
            (fun i => (t i : ZMod N)) y : F) := by
  intro R
  have hR : R.val = 1 := by
    ext i j
    change LinearMap.toMatrix' (ρ 1).toLinearMap (h i) (h j) = _
    rw [map_one, LinearMap.toMatrix'_apply]
    change (Pi.single (h j) 1 : Letter S → ZMod N) (h i) = _
    simp [Pi.single_apply, Matrix.one_apply]
  have hperm : pairOrbitPermN7 Multiplicative.toAdd R = Equiv.refl G := by
    apply Equiv.ext
    intro y
    apply Multiplicative.toAdd.injective
    rw [pairOrbitPermLabelN7, show (↑R : Matrix (Fin d) (Fin d) (ZMod N)) = 1 from hR,
      Matrix.one_mulVec] <;> rfl
  have hdual : curveBoxDual R.val R.isUnit 1 = (Multiplicative.toAdd : G → Fin d → ZMod N) := by
    funext y
    have he : Matrix.vecMul (curveBoxDual R.val R.isUnit 1 y) R.val =
        (1 : (ZMod N)ˣ).val • y.toAdd := by
      funext j
      exact curveBoxDual_matrix R.val R.isUnit 1 y j
    calc
      _ = Matrix.vecMul (curveBoxDual R.val R.isUnit 1 y) 1 := (Matrix.vecMul_one _).symm
      _ = Matrix.vecMul (curveBoxDual R.val R.isUnit 1 y) R.val :=
        congrArg (Matrix.vecMul (curveBoxDual R.val R.isUnit 1 y)) hR.symm
      _ = _ := by simpa using he
  have hstd : τ (ζ : F) = ZMod.stdAddChar (1 : ZMod N) := by
    by_cases hN : N = 1
    · subst N
      have hz : (ζ : F) = 1 := by simpa using hζ
      rw [hz, map_one, Subsingleton.elim (1 : ZMod 1) 0, AddChar.map_zero_eq_one]
    · haveI : Fact (1 < N) := ⟨by have := NeZero.ne N; omega⟩
      rw [← shiftStandard, ZMod.val_one, pow_one, h₀]
  obtain ⟨χ₀,hinj,hmul,hmain,hall⟩ := pairRealCharacterN7 h ρ τ ζ hζ h₀
  refine ⟨hR,hperm,hdual,hstd,χ₀,hinj,hmul,?_,?_⟩
  · intro x y
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hmain x y
  intro y t
  have he := (hall 1).2 1 hstd y t
  change realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N
    (curveBoxTransport R.val R.isUnit y.toAdd))) t =
      τ (globalShiftChar χ₀ (curveBoxDual R.val R.isUnit 1)
        (curveBoxDual_bijective R.val R.isUnit 1) (fun i => (t i : ZMod N)) y : F) at he
  have ht : curveBoxTransport R.val R.isUnit y.toAdd = y.toAdd := by
    rw [curveBoxTransport_apply, hR, Matrix.one_mulVec]
  rw [ht] at he
  have changeLabel (q : G → Fin d → ZMod N) (hq : Function.Bijective q)
      (eq : q = Multiplicative.toAdd) :
      globalShiftChar χ₀ q hq (fun i => (t i : ZMod N)) y =
      globalShiftChar χ₀ Multiplicative.toAdd Multiplicative.toAdd.bijective
        (fun i => (t i : ZMod N)) y := by
    subst q
    rfl
  rw [changeLabel _ _ hdual] at he
  exact he

theorem pairRealIdentityModeN7 {k m J : ℕ} {β : Type} [Fintype β]
    (τ : F →ₐ[ℚ] ℂ) (χ₀ : G → G →* Fˣ)
    (phase : ∀ (y : G) (t : Fin d → ℤ),
        realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N y.toAdd)) t =
          τ (globalShiftChar χ₀ Multiplicative.toAdd Multiplicative.toAdd.bijective
            (fun i => (t i : ZMod N)) y : F))
    (V : Matrix (Fin d) (Fin d) ℂ) (r : Fin k × β) (u : BoundedFrequency d m) :
    frequencyIdeal τ.toRingHom (fun _ => χ₀) (fun _ => Multiplicative.toAdd)
      (fun _ => Multiplicative.toAdd.bijective) (fun _ => V) J r u =
      globalShiftLetter J (fun y : G =>
        realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N y.toAdd)) (-u.val))
        (V *ᵥ (fun i => -(u.val i : ℂ))) := by
  have hh (y : G) := phase y (-u.val)
  simp only [Pi.neg_apply, Int.cast_neg] at hh
  unfold frequencyIdeal
  simp only [hh]
  <;> rfl

#print axioms pairRealIdentityModeN7
#print axioms pairRealIdentityN7
end Q484.JointCrystal


