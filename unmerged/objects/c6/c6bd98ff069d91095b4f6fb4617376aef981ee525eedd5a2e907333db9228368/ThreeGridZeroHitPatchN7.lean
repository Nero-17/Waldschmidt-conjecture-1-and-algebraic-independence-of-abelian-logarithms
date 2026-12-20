import Q484.MixedSlots.ThreeShiftPoleLongN7
import Q484.MixedSlots.ThreeGridZeroHitUnionN7
import Q484.MixedSlots.ThreeGridZeroPatchN7

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.Height Q484.JointCrystal Q484.Smooth Q484.Local Q484.Arch
open scoped Classical
attribute [local instance] jetAdditive
set_option maxHeartbeats 2300000

theorem threeGridZeroHitPatchN7 {m k d : ℕ} [NeZero (m^k)]
    {B V W : Type} [Nonempty B] [Fintype B]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : B → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)

    (slot : B → Fin 2 ↪ Fin d)
    {E : V ⊕ W → B → Type} [∀ v i, AddCommGroup (E v i)]
    (place : ∀ v i, WeierstrassCurve.Affine.Point ((curve i).baseChange Ω) →+ E v i)
    (hp : ∀ v i, Function.Injective (place v i))
    (base : ∀ v i, E v i)
    {M : V → Type} [∀ v, NormedField (M v)] [∀ v, IsUltrametricDist (M v)]
    [∀ v, CharZero (M v)] [∀ v, DecidableEq (M v)]
    (model : ∀ v, B → WeierstrassCurve.Affine (M v))
    (j : ∀ v l, E (.inl v) l →+ (model v l).Point)
    (hj : ∀ v l, Function.Injective (j v l))
    (integral : ∀ v l, ‖(model v l).a₁‖ ≤ 1 ∧ ‖(model v l).a₂‖ ≤ 1 ∧ ‖(model v l).a₃‖ ≤ 1 ∧
      ‖(model v l).a₄‖ ≤ 1 ∧ ‖(model v l).a₆‖ ≤ 1)
    (radius : V → ℝ) (hr : ∀ v, 0 ≤ radius v)
    (hs : ∀ v, radius v < ‖((m^k:ℕ):M v)‖)
    (J : ℕ) (perm : V → Equiv.Perm (Multiplicative (Fin d → ZMod (m^k))))
    {A U : Type} [Field A] (embed : ∀ v, A →+* M v) (R : ℕ) (H scale : ℝ) :
    let G := Multiplicative (Fin d → ZMod (m^k))
    let IX := JetIndex d J × G
    let D := fun i => ({0} : Finset (WeierstrassCurve.Affine.Point ((curve i).baseChange Ω)))
    let L := threeShiftPoleLabelsN7 D
    let a := threeShiftPoleCenterN7 D place base
    let c := Fintype.card B * Fintype.card G / (m^k)^2
    let hit := fun (v : V) (x : G) => ∃ l : L, threeShiftLongDiskN7 (model v l.1) (radius v)
      (j v l.1 (threeShiftBettiReadN7 β place (m^k) (.inl v) l.1
        (threeShiftSlotProjN7 slot l.1 (perm v x)) - a (.inl v) l))
    ∀ (left : U → Matrix IX IX A) (raw : ∀ v, U → Matrix IX IX (M v)),
    let sample := fun v u => waveShear (Equiv.prodCongr (Equiv.refl (JetIndex d J)) (perm v)) (raw v u)
    (Fintype.card (JetIndex d J) * c) * R^31 ≤ 1 * Fintype.card IX →
    (∀ v u i j, ‖embed v (left u i j)‖ ≤ (2:ℝ)^H) →
    (∀ v u (i : IX), hit v i.2 → ∀ j, ‖sample v u i j‖ ≤ (2:ℝ)^H) →
    (∀ v u (i : IX), ¬ hit v i.2 → ∀ j,
      ‖embed v (left u i j) - sample v u i j‖ ≤ (2:ℝ)^(-40*scale)) →
    ∃ (deleted : ℕ) (original : ∀ v, U → Matrix IX IX (M v)),
      deleted * R^31 ≤ 1 * Fintype.card IX ∧
      (∀ v u, ((left u).map (embed v) - original v u).rank ≤ deleted) ∧
      (∀ v u i j, ‖original v u i j‖ ≤ (2:ℝ)^H) ∧
      (∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ (2:ℝ)^(-40*scale)) := by
  intro G IX D L a c hit left raw sample budget hnorm caps error
  obtain ⟨bad,mem,count,_⟩ := threeGridZeroHitUnionN7 (m:=m) (k:=k)
    β D slot place hp base model j hj integral radius hr hs J perm
    (r:=0) (fee:=0) (by simp)
  have card : (∑ i, (D i).card) = Fintype.card B := by simp [D]
  rw [card] at count
  obtain ⟨original,hu,ho,ht⟩ := threeGridZeroPatchN7 (d:=d) (J:=J)
    embed left sample bad count hnorm
    (fun v u i hi => caps v u i ((mem v i.2).mp hi))
    (fun v u i hi => error v u i (mt (mem v i.2).mpr hi))
  exact ⟨_,original,budget,hu,ho,ht⟩

#print axioms threeGridZeroHitPatchN7
end Q484.Crystal.NeroFirstCopy
