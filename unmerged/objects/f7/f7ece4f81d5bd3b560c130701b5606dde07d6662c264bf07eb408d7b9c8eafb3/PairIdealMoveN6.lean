import Q484.MixedFull.ProductJet
import Q484.CompareFull.ExpandAlphabet

namespace Q484.JointCrystal
open Q484.Smooth Q484.Mixed Q484.Arch Q484.CompareFull Matrix
open scoped Classical
set_option maxHeartbeats 1500000

theorem pairIdealMoveN6 {G : Type} [Fintype G] [DecidableEq G] {d : ℕ}
    (J : ℕ) (π : Equiv.Perm G) (ψ : G → ℂ) (w : Fin d → ℂ) :
    globalShiftLetter J (ψ ∘ π) w =
      (globalShiftLetter J ψ w).submatrix (productPerm d J π) (productPerm d J π) := by
  ext a b
  simp only [Matrix.submatrix_apply, productPerm, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply, globalShiftLetter, shiftedJet, Matrix.of_apply,
    globalJetOrder, Equiv.coe_fn_mk, Equiv.apply_eq_iff_eq, stationJetCoeff,
    Function.comp_apply]
  change (if a.2 = b.2 ∧ b.1.val ≤ a.1.val then
    ψ (π b.2) * ∏ j, w j ^ ((a.1.val - b.1.val) j) /
      (((a.1.val - b.1.val) j).factorial : ℂ) else 0) = _
  by_cases h : a.2 = b.2 ∧ b.1.val ≤ a.1.val
  · simp only [if_pos h]
  · simp only [if_neg h]

theorem pairIdealFrequencyMoveN6 {k d m N : ℕ} [NeZero N] {β G K : Type}
    [Group G] [Fintype G] [DecidableEq G] [Field K] [CharZero K]
    (τ : K →+* ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (phase a))
    (U : Fin k × β → Matrix (Fin d) (Fin d) ℂ)
    (J : ℕ) (r : Fin k × β) (u : BoundedFrequency d m)
    (π : Equiv.Perm G) (label : G → Fin d → ZMod N)
    (pairing : ∀ b g, τ (χ r b g : K) = ZMod.stdAddChar (dotProduct (phase r b) (label g))) :
    globalShiftLetter J
      (fun g => (ZMod.stdAddChar (dotProduct (fun i => -(u.val i : ZMod N)) (label (π g))) : ℂ))
      (U r *ᵥ (fun i => -(u.val i : ℂ))) =
      (frequencyIdeal τ χ phase hq U J r u).submatrix (productPerm d J π) (productPerm d J π) := by
  unfold frequencyIdeal
  rw [← pairIdealMoveN6]
  congr 1
  funext g
  simp only [Function.comp_apply]
  unfold globalShiftChar
  rw [pairing]
  let e := Equiv.ofBijective (phase r) (hq r)
  have he (v : Fin d → ZMod N) : phase r (e.symm v) = v := e.apply_symm_apply v
  rw [he]

#print axioms pairIdealFrequencyMoveN6
end Q484.JointCrystal

