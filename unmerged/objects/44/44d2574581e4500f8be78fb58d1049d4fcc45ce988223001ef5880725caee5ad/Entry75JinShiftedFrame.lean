import Q484.JointCrystal.Entry75JinShiftedDisk
import Q484.JointCrystal.Entry75JinShiftedBase
namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
open Q484.Curve Q484.Main
variable {K : Type} [Field K] [NumberField K] (M : Bool → WeierstrassCurve K) [∀ b, (M b).IsElliptic]
set_option quotPrecheck false
set_option synthInstance.maxSize 8192
variable [((markedShort ((M true).c₄/12) ((M true).c₆/216))).IsElliptic]
attribute [local instance] ActionJinModel.group ActionJinModel.comm
variable [Algebra K ℂ] [(((markedShort ((M true).c₄/12) ((M true).c₆/216)).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    (jin : ActionJinModel (markedShort ((M true).c₄/12) ((M true).c₆/216)).a₄ (markedShort ((M true).c₄/12) ((M true).c₆/216)).a₆)

set_option maxHeartbeats 4200000
open Filter Q484.Scales Q484.Smooth
include M in
theorem entry75JinShiftedFrame (S : Entry75JinSelection ((M true).c₄/12) ((M true).c₆/216) D jin)
    {L : Type} [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [IsUltrametricDist L] [CompleteSpace L]
    (integral : ∀ b, ‖algebraMap K L (M b).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M b).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₆‖ ≤ 1) :
    ∀ {I : Type} [LinearOrder I] [Fintype I] {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)),
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    ∀ {F : Type} [NormedField F] [CharZero F] [DecidableEq F] [Countable F]
    [Algebra K F] (e : F →ₐ[K] D),
    let Ds := fun b => (markedShort ((M b).c₄/12) ((M b).c₆/216)).baseChange F
    let Ms := fun b => (M b).map (algebraMap K F)
    let h := entry75JinShiftedModels M (fun b => (M b).c₄/12) (fun b => (M b).c₆/216) (fun _ => rfl) (fun _ => rfl) e
    let h₁ := h.1
    let h₂ := h.2.1
    let h₃ := h.2.2.1
    let h₄ := h.2.2.2.1
    let h₆ := h.2.2.2.2.1
    ∀ [∀ b, (Ms b).IsElliptic] [∀ b, (Ds b).IsElliptic]
    (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N) (φs : ∀ b, Bs b ≃+ (Ds b).Point),
    ∃ β : (Ds true).Point → F, JetModelSlopeLaw (Ds true) (Ms true) (centerRestrict N
      (gridModelEquiv (Ms true).toAffine (Ds true) (h₁ true) (h₂ true) (h₃ true) (h₄ true) (h₆ true))) β ∧
    ∀ {U V G A : Type} [AddCommGroup G] (π : I → G →+ Bs true) (R Q : G) (_ : N • Q = R)
      (p : ℕ) [Fact p.Prime] (_ : ¬ p ∣ N)
      [NormedAlgebra ℚ_[p] L] (τ : A → F →ₐ[K] L)
      [∀ v, ((Ms true).map (τ v).toRingHom).IsElliptic]
      (ix : I → V) (_ : Function.Injective ix) (cut : ℕ) (poles : I → Bs true)
      (P : I → (markedShort ((M true).c₄/12) ((M true).c₆/216)).Point) (n : ℕ)
      (_ : chosenJinFixedFrame L (M true) p P n)
      (_ : ∀ i, φs true (π i R) = weierstrassBasePoint (markedShort ((M true).c₄/12) ((M true).c₆/216)) F ((n:ℤ) • P i)),
    let g := fun v => (τ v).toRingHom
    let inc := fun v => (rankArchDiskLong (Ds true) (g v) ((Ms true).map (g v)) (h₁ true) (h₂ true) (h₃ true)
      (by rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄ (Ms true)])
      (by rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆ (Ms true)])).comp (φs true).toAddMonoidHom
    ∃ pt : V → L, ∃ H : ∀ v, AddSubgroup ((Ms true).map (g v)).toAffine.Point,
    (∀ i, ‖pt (ix i)‖ ≤ ((p:ℝ)^6)⁻¹) ∧
    let compatible := fun v (r : I → ZMod N × ZMod N) => ∀ j,
      rankArchTorusRow (π j) ((H v).comap (inc v)) Q = QuotientAddGroup.mk' ((H v).comap (inc v)) ((labs true).symm (r j)).val
    let G' := Multiplicative (Fin d → ZMod N)
    let pure := entry75JinAtomicPure Ds Bs labs φs idx p (fun j => π j Q)
    let approx := entry75JinAtomicApprox Ds Bs labs φs idx p β ((Ms true).c₄/12) ix cut
    let δ := (((p:ℝ)^2)⁻¹)^(cut+1)
    let R' := smoothR m
      ∃ r : A → I → ZMod N × ZMod N, (∀ v, compatible v (r v)) ∧
      ∀ (c : A → PairIndex I → ZMod N)
        (b : A → (I → ZMod N × ZMod N) → PairIndex I → ZMod N),
      let shift := fun v => rankArchShift idx (r v) (c v) (fun _ a _ => b v a)
      ∃ except : A → U → Finset G',
        (∀ v u y, y ∉ except v u → ∀ w, localPair 1 δ (g v (pure y w))
          (MvPolynomial.eval pt (MvPolynomial.map (g v) (approx (shift v y) w)))) ∧
        ∀ J : ℕ,
        let deleted := Fintype.card (JetIndex d J) * (Fintype.card G' / ⌊R'⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R'^31 ≤ Fintype.card (JetIndex d J × G') := by
  intro I _ _ d idx
  filter_upwards [entry75JinShiftedBase (fun b => (M b).c₄/12) (fun b => (M b).c₆/216) D jin S M (fun _ => rfl) (fun _ => rfl) integral idx] with m rows
  intro k hk N F _ _ _ _ _ e Ds Ms h h₁ h₂ h₃ h₄ h₆ _ _ Bs _ _ labs φs
  obtain ⟨β,law,run⟩ := rows k hk e Bs labs φs
  refine ⟨β,law,?_⟩
  intro U V G A _ π R Q hQ p _ cop _ τ _ ix inj cut poles P n frame base g inc
  obtain ⟨W,T,pt,H,param,hw,flow,hz,he,hR⟩ :=
    entry75JinShiftedDisk (M true) p P n frame τ π R (φs true).toAddMonoidHom base
      (fun v => (Ms true).map (g v)) (fun _ => rfl)
      (fun v => by change g v (Ds true).a₄ = _; rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄ (Ms true)])
      (fun v => by change g v (Ds true).a₆ = _; rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆ (Ms true)])
  have eq : ∀ i, Function.extend ix pt (fun _ => 0) (ix i) = pt i := fun i => inj.extend_apply _ _ i
  refine ⟨Function.extend ix pt (fun _ => 0),H,fun i => by rw [eq]; exact hz i,?_⟩
  exact run (U:=U) (L':=fun _ => L) π R Q hQ p cop g (fun _ => W) (fun _ => T) ix
    (fun _ => Function.extend ix pt (fun _ => 0)) cut H param poles
    (fun v z => congrArg norm ((τ v).commutes z)) hw flow (fun _ i => by rw [eq]; exact hz i) he
    (fun v i => by rw [eq]; exact hR v i)
#print axioms entry75JinShiftedFrame
end Q484.HeightGrid
