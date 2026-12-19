import Q484.JointCrystal.ActualColumnPool
import Q484.Height.FibreRealization
namespace Q484.JointCrystal
open Q484.Height Q484.Readout
variable {I A L X E F : Type} [LinearOrder I] [AddCommGroup A] [Field L] [AddCommGroup X]
  [AddCommGroup E] [Field F] [Algebra F L] [Algebra L ℂ] [Algebra F ℂ]
  [IsScalarTower F L ℂ] [IsAlgClosed L] {N : ℕ} [NeZero N]
  {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]

theorem chainRootPureValue (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (hroot : algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N))
    (w : killedBy N (Additive Lˣ)) :
    Additive.ofMul (Units.map (algebraMap F L).toMonoidHom
      (root (canonicalBettiRoot L N (NeZero.ne _) w)).val.toMul) = w.val := by
  let e := canonicalBettiRoot L N (NeZero.ne N)
  let m := (e w).val
  have he : (m : ZMod N) = e w := ZMod.natCast_zmod_val _
  have hw : w.val.toMul = canonicalRoot L N (NeZero.ne _) ^ m := by
    let z : killedBy N (Additive Lˣ) := ⟨Additive.ofMul (canonicalRoot L N (NeZero.ne _)),
      (canonicalRoot_primitive L N (NeZero.ne _)).pow_eq_one⟩
    have hz : m • z = w := e.injective ((canonicalBettiRoot_pow L N (NeZero.ne _) (m • z) m rfl).trans he)
    rw [← hz]
    rfl
  have h1 : algebraMap F L ((root 1).val.toMul : F) = (canonicalRoot L N (NeZero.ne _) : L) := by
    apply (algebraMap L ℂ).injective
    rw [← IsScalarTower.algebraMap_apply F L ℂ,hroot,canonicalRoot_spec]
  change Additive.ofMul (Units.map (algebraMap F L).toMonoidHom (root (e w)).val.toMul) = _
  rw [← he,show (m : ZMod N) = m • (1 : ZMod N) by simp, map_nsmul]
  apply Additive.toMul.injective
  apply Units.ext
  change algebraMap F L (((root 1).val.toMul ^ m : Fˣ) : F) = _
  rw [hw,Units.val_pow_eq_pow_val,map_pow,h1,Units.val_pow_eq_pow_val]

theorem chainRootPure
    (π : ∀ j, H j →+ A) (ι : ∀ j, Additive Lˣ →+ H j)
    (hex : ∀ j y, π j y = 0 ↔ ∃ z, ι j z = y)
    (φ : X ≃+ fibreGroup π) (inj : ∀ j, Function.Injective (ι j))
    (tower : E →+ X) {D : Type} [AddCommGroup D] (β : killedBy N A ≃+ D)
    (basis : killedBy N E ≃+ (I → D) × (PairIndex I → ZMod N))
    (hb : ∀ z, (basis z).1 = coordinateKilledBy N I β
      (torsionProjection N (realizedProjection π φ) (torsionProjection N tower z)))
    (kt : ∀ z w, torsionProjection N tower z = torsionProjection N (realizedInjection π ι hex φ) w →
      (basis z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (hroot : algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N))
    (x : killedBy N E) (hx : (basis x).1 = 0) (j : PairIndex I) :
    realizedComponent π φ j (tower x.val) = ι j (Additive.ofMul (Units.map
      (algebraMap F L).toMonoidHom (root ((basis x).2 j)).val.toMul)) := by
  rw [hb,map_eq_zero_iff _ (coordinateKilledBy N I β).injective] at hx
  have hz : fibreProjection π (φ (tower x.val)) = 0 := congrArg Subtype.val hx
  obtain ⟨y,hy⟩ := (fibre_exact π ι hex _).mp hz
  have hyN : N • y = 0 := by
    apply fibreInjection_injective π ι hex inj
    rw [map_nsmul,hy,← map_nsmul,← map_nsmul,show N • x.val = 0 from x.property,map_zero,map_zero,map_zero]
  let w : killedBy N (PairIndex I → Additive Lˣ) := ⟨y,hyN⟩
  have h := kt x w (Subtype.ext (show tower x.val = φ.symm (fibreInjection π ι hex y) by
    rw [hy,φ.symm_apply_apply]))
  rw [h]
  let v : killedBy N (Additive Lˣ) := ⟨y j,congrFun hyN j⟩
  change fibreComponent π j (φ (tower x.val)) = ι j (Additive.ofMul (Units.map
    (algebraMap F L).toMonoidHom (root (canonicalBettiRoot L N (NeZero.ne _) v)).val.toMul))
  rw [chainRootPureValue root hroot,← hy]
  rfl
#print axioms chainRootPure
end Q484.JointCrystal
