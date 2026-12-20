import Q484.JointCrystal.PairFrequencyPhysicalN6
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
open Q484.Stopping Q484.Corners Q484.PositiveSection
open scoped Classical
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
open Q484.SingleCrystal Q484.HeightGrid IsDedekindDomain NumberField
open scoped NumberField
set_option maxHeartbeats 7500000
open Q484.General Q484.Mixed Q484.Crystal Q484.JointCrystal Q484.CrystalFull Q484.TraceNext Q484.HeightFull
open Q484.Arch Matrix
theorem pairCharacterDataN7 {d N : ℕ} [NeZero N] {G K : Type}
    [Group G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (ζ : Kˣ) (hζ : τ (ζ : K) = ZMod.stdAddChar (1 : ZMod N))
    (label : G ≃ (Fin d → ZMod N)) (hm : ∀ x y, label (x*y) = label x + label y) :
    ∃ χ : G → G →* Kˣ, Function.Injective χ ∧ (∀ x y, χ (x*y) = χ x * χ y) ∧
      (∀ b g, χ b g = ζ ^ (dotProduct (label b) (label g)).val) ∧
      ∀ b g, τ (χ b g : K) = ZMod.stdAddChar (dotProduct (label b) (label g)) := by
  have hp (t : ZMod N) : τ ((ζ ^ t.val : Kˣ) : K) = ZMod.stdAddChar t := by
    rw [Units.val_pow_eq_pow_val, map_pow, hζ]
    have aux (n : ℕ) : ZMod.stdAddChar (1 : ZMod N) ^ n = ZMod.stdAddChar (n : ZMod N) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, Nat.cast_succ, AddChar.map_add_eq_mul]
    rw [aux, ZMod.natCast_zmod_val]
  let χ : G → G →* Kˣ := fun b =>
    { toFun := fun g => ζ ^ (dotProduct (label b) (label g)).val
      map_one' := by
        have h : label 1 = 0 := by simpa using (hm 1 1).symm
        simp [h]
      map_mul' := by
        intro x y
        apply Units.ext
        apply (show Function.Injective (fun t : K => τ t) from τ.injective)
        dsimp only
        rw [Units.val_mul, map_mul τ, hp, hp, hp, hm x y, dotProduct_add, AddChar.map_add_eq_mul] }
  have pair (b g : G) : τ (χ b g : K) = ZMod.stdAddChar (dotProduct (label b) (label g)) :=
    hp _
  refine ⟨χ, ?_, ?_, fun _ _ => rfl, pair⟩
  · intro x y h
    apply label.injective
    funext i
    obtain ⟨b,hb⟩ := label.surjective (Pi.single i 1)
    have he := (pair x b).symm.trans ((congrArg (fun t : G →* Kˣ => τ (t b : K)) h).trans (pair y b))
    rw [hb, dotProduct_single, dotProduct_single, mul_one, mul_one] at he
    exact ZMod.injective_stdAddChar he
  · intro x y
    ext g
    apply (show Function.Injective (fun t : K => τ t) from τ.injective)
    dsimp only [MonoidHom.mul_apply]
    rw [Units.val_mul, map_mul τ, pair, pair, pair, hm x y, add_dotProduct, AddChar.map_add_eq_mul]

#print axioms pairCharacterDataN7
end Q484.MovingCompare

