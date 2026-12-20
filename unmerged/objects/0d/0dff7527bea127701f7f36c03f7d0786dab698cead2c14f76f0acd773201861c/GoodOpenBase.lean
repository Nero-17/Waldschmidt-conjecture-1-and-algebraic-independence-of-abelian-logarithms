import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Ideal.GoingUp

namespace Q484.Height
open NumberField IsLocalRing

variable {K : Type} [Field K] [NumberField K]

theorem good_open_units (s : 𝓞 K) (hs : s ≠ 0) :
    ∃ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) ∧ ∀ l : ℕ, l.Prime → l ∉ S →
      ∀ {O : Type} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) l]
        (base : 𝓞 K →+* O), IsUnit (base s) := by
  have hd : Ideal.span {s} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hs
  obtain ⟨d, hm, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.under_ne_bot ℤ hd)
  refine ⟨d.natAbs.primeFactors, fun l hl => (Nat.mem_primeFactors.mp hl).1, ?_⟩
  intro l hl hgood O _ _ _ base
  have hdiv : s ∣ (d : 𝓞 K) := by
    simpa using Ideal.mem_span_singleton.mp (show algebraMap ℤ (𝓞 K) d ∈ Ideal.span {s} from hm)
  apply isUnit_of_dvd_unit (map_dvd base hdiv)
  rw [map_intCast]
  by_contra hu
  have hz := (residue_eq_zero_iff (R := O) (x := (d : O))).mpr hu
  rw [map_intCast, CharP.intCast_eq_zero_iff (ResidueField O) l] at hz
  exact hgood (Nat.mem_primeFactors.mpr ⟨hl, by simpa using Int.natAbs_dvd_natAbs.mpr hz,
    Int.natAbs_ne_zero.mpr hn⟩)

noncomputable def goodOpenGeneric (s : 𝓞 K) (hs : s ≠ 0) : Localization.Away s →+* K :=
  IsLocalization.Away.lift s (g := algebraMap (𝓞 K) K)
    (isUnit_iff_ne_zero.mpr ((IsFractionRing.injective (𝓞 K) K).ne hs |>.trans_eq (map_zero _)))

theorem good_open_factor (s : 𝓞 K) (hs : s ≠ 0) {O H : Type} [CommRing O] [Field H]
    (base : 𝓞 K →+* O) (hu : IsUnit (base s)) (j : O →+* H) (k : K →+* H)
    (compat : ∀ x : 𝓞 K, j (base x) = k x) :
    ∃! b : Localization.Away s →+* O, b.comp (algebraMap (𝓞 K) _) = base ∧
      j.comp b = k.comp (goodOpenGeneric s hs) := by
  let b : Localization.Away s →+* O := IsLocalization.Away.lift s hu
  have hb : b.comp (algebraMap (𝓞 K) _) = base := RingHom.ext (IsLocalization.Away.lift_eq s hu)
  refine ⟨b, ⟨hb, ?_⟩, fun y hy => IsLocalization.ringHom_ext (Submonoid.powers s) (hy.1.trans hb.symm)⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext x
  simp only [RingHom.comp_apply, b, goodOpenGeneric, IsLocalization.Away.lift_eq]
  exact compat x

end Q484.Height
