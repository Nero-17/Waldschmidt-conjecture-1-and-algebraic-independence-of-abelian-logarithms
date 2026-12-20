import Q484.JointCrystal.CurveBoxSectionPlace
import Q484.Height.KilledModule

namespace Q484.CrystalFull
open Q484.Height
noncomputable section
variable {N : ℕ} {A D Y : Type} [AddCommGroup A] [AddCommGroup D] [AddCommGroup Y]
    (t₀ : killedBy N D ≃+ killedBy N Y) (t : killedBy N A ≃+ killedBy N Y)

def jetLabel : killedBy N A ≃+ killedBy N D := t.trans t₀.symm

theorem jetLabel_spec (x : killedBy N A) :
    t₀ (jetLabel t₀ t x) = t x := t₀.apply_symm_apply _

theorem jetLabel_zero (x : killedBy N A) :
    jetLabel t₀ t x = 0 ↔ x = 0 := (jetLabel t₀ t).map_eq_zero_iff

theorem jetLabel_shift (x y : killedBy N A) (n : ℤ) :
    jetLabel t₀ t (x - n • y) = jetLabel t₀ t x - n • jetLabel t₀ t y := by
  rw [map_sub, map_zsmul]

attribute [local instance] killedByModule

def jetLabelLinear : killedBy N A ≃ₗ[ZMod N] killedBy N D where
  toAddEquiv := jetLabel t₀ t
  map_smul' := ((jetLabel t₀ t).toAddMonoidHom.toZModLinearMap N).map_smul

variable {I : Type} (offZero : Set I)

abbrev JetGrid (N : ℕ) (E : Type) [AddCommGroup E] (offZero : Set I) :=
  {x : I → killedBy N E // ∀ i ∈ offZero, x i ≠ 0}

def jetLabelGrid : JetGrid N A offZero ≃ JetGrid N D offZero where
  toFun x := ⟨fun i => jetLabel t₀ t (x.val i),
    fun i hi h => x.property i hi ((jetLabel_zero t₀ t _).mp h)⟩
  invFun y := ⟨fun i => (jetLabel t₀ t).symm (y.val i), by
    intro i hi h
    exact y.property i hi ((jetLabel t₀ t).symm.injective (h.trans (map_zero (jetLabel t₀ t).symm).symm))⟩
  left_inv x := Subtype.ext (funext fun i => (jetLabel t₀ t).symm_apply_apply (x.val i))
  right_inv y := Subtype.ext (funext fun i => (jetLabel t₀ t).apply_symm_apply (y.val i))

/-- The same central array, indexed by any additional jet indices, at every place. -/
theorem jetLabel_split {V J R : Type} [Semiring R]
    {F : V → Type} [∀ v, AddCommGroup (F v)]
    (red₀ : ∀ v, killedBy N D ≃+ killedBy N (F v))
    (red : ∀ v, killedBy N A ≃+ killedBy N (F v))
    [Fintype (JetGrid N A offZero)] [Fintype (JetGrid N D offZero)]
    (coeff : JetGrid N D offZero → J → R) (eval : V → JetGrid N A offZero → R)
    (v : V) (j : J) :
    (∑ x, coeff (jetLabelGrid (red₀ v) (red v) offZero x) j * eval v x) =
    ∑ y, coeff y j * eval v ((jetLabelGrid (red₀ v) (red v) offZero).symm y) := by
  let e := jetLabelGrid (red₀ v) (red v) offZero
  simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun y => coeff y j * eval v (e.symm y))

end
end Q484.CrystalFull




