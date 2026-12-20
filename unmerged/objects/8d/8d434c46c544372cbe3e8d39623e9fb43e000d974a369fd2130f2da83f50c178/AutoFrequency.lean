import Q484.CompareFull.ExpandAlphabet
import Q484.MixedFull.CharacterFrequency

namespace Q484.CompareFull
open Q484.Smooth Q484.Mixed Matrix
open scoped Classical

variable {k d m : ℕ} {β : Type} [Fintype β] [DecidableEq β]

noncomputable def autoFrequency (N : ℕ) [NeZero N]
    (U : Fin k → Matrix (Fin d) (Fin d) ℂ) (J : ℕ) (r : Fin k × β)
    (w : BoundedFrequency d m) :=
  globalShiftLetter J
    (fun y : Multiplicative (Fin d → ZMod N) =>
      (ZMod.stdAddChar (1 : ZMod N)) ^
        (dotProduct (fun i => -(w.val i : ZMod N)) y.toAdd).val)
    (U r.1 *ᵥ (fun i => -(w.val i : ℂ)))

theorem frequencyIdeal_eq_auto {N : ℕ} [NeZero N]
    {K : Type} [Field K] [NumberField K]
    (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N))
    (char : Multiplicative (Fin d → ZMod N) → Multiplicative (Fin d → ZMod N) →* Kˣ)
    (hval : ∀ x y, (char x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (U : Fin k → Matrix (Fin d) (Fin d) ℂ) (J : ℕ) (r : Fin k × β)
    (w : BoundedFrequency d m) :
    frequencyIdeal σ₀.toRingHom (fun _ => char) divisionQ divisionQ_bijective
      (fun a => U a.1) J r w = autoFrequency N U J r w := by
  let e := Equiv.ofBijective (divisionQ (N := N) (d := d) r)
    (divisionQ_bijective r)
  have he (v : Fin d → ZMod N) : (e.symm v).toAdd = v := e.apply_symm_apply v
  unfold frequencyIdeal autoFrequency
  congr 1
  funext y
  unfold globalShiftChar
  rw [hval, map_pow, show σ₀.toRingHom ζ = ZMod.stdAddChar (1 : ZMod N) from hζ]
  change (ZMod.stdAddChar (1 : ZMod N)) ^
    (dotProduct (e.symm (fun i => -(w.val i : ZMod N))).toAdd y.toAdd).val = _
  rw [he]

end Q484.CompareFull
