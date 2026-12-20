import Q484.HeightFull.ChosenJinOuterDeep
import Q484.HeightFull.ChosenJinBaseParams
import Q484.JointCrystal.Entry75JinShiftedBase
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.HeightDisk Q484.HeightGrid Q484.Crystal WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
variable {K F L I A G V : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    [DecidableEq F] [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [IsUltrametricDist L] [CompleteSpace L] [AddCommGroup G] [AddCommGroup V]

theorem entry75JinUniformDisk (M : WeierstrassCurve K) [M.IsElliptic]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (P : I → (markedShort (M.c₄/12) (M.c₆/216)).Point) (n : ℕ)
    (frame : chosenJinFixedFrame L M p P n) :
    ∃ pt : I → L, (∀ i, ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹) ∧
    ∀ {F A G V : Type} [Field F] [Algebra K F] [DecidableEq F] [AddCommGroup G] [AddCommGroup V]
    (τ : A → F →ₐ[K] L)
    (π : I → G →+ V) (R : G),
    let J := markedShort (M.c₄/12) (M.c₆/216)
    letI := entry75ShortElliptic M
    ∀ [(J.baseChange F).IsElliptic] (φ : V →+ (J.baseChange F).Point)
    (_ : ∀ i, φ (π i R) = weierstrassBasePoint J F ((n:ℤ) • P i))
    (E : A → WeierstrassCurve L) [∀ v, (E v).IsElliptic]
    (_ : ∀ v, E v = (M.map (algebraMap K F)).map (τ v).toRingHom)
    (s4 : ∀ v, τ v (J.baseChange F).a₄ = -(E v).c₄/48)
    (s6 : ∀ v, τ v (J.baseChange F).a₆ = -(E v).c₆/864),
    let inc := fun v => (rankArchDiskLong (J.baseChange F) (τ v).toRingHom (E v)
      (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F))
      (s4 v) (s6 v)).comp φ
    ∃ W T : PowerSeries L, ∃ H : ∀ v, AddSubgroup (E v).toAffine.Point,
    ∃ param : ∀ v, parameterDisk p L ≃+ H v,
    (∀ v, LongWEquation (E v) W) ∧
    (∀ v, PowerSeries.derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField (E v) W)) ∧
    (∀ v (q : parameterDisk p L), (param v q).val = longGroupPoint (E v) W T q.val) ∧
    (∀ v i, inc v (π i R) = longGroupPoint (E v) W T (pt i)) := by
  obtain ⟨W,T,hw,hflow,H,param,he,pt,hpt,hproj⟩ := frame
  refine ⟨pt,hpt,?_⟩
  intro F A G V _ _ _ _ _ τ π R J _ φ base E hE hmap s4 s6
  letI : J.IsElliptic := entry75ShortElliptic M
  have heq : E = fun _ => M.map (algebraMap K L) :=
    funext fun v => (hmap v).trans (chosenJinBaseFieldMap M (τ v))
  subst E
  letI : (M.map (algebraMap K L)).IsElliptic :=
    ⟨by rw [WeierstrassCurve.map_Δ]; exact M.isUnit_Δ.map _⟩
  intro inc
  refine ⟨W,T,fun _ => H,fun _ => param,fun _ => hw,fun _ => hflow,fun _ => he,?_⟩
  intro v i
  dsimp only [inc,AddMonoidHom.comp_apply]
  rw [base,natCast_zsmul]
  have h₄ : J.a₄ = -M.c₄/48 := by change -(M.c₄/12)/4 = _; ring
  have h₆ : J.a₆ = -M.c₆/864 := by change -(M.c₆/216)/4 = _; ring
  exact (chosenJinBaseField M (τ v) J rfl rfl rfl h₄ h₆ (n • P i)).trans (hproj i)
#print axioms entry75JinUniformDisk
end Q484.JointCrystal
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
theorem entry75JinUniformFrame (S : Entry75JinSelection ((M true).c₄/12) ((M true).c₆/216) D jin)
    {L : Type} [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [IsUltrametricDist L] [CompleteSpace L]
    (integral : ∀ b, ‖algebraMap K L (M b).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M b).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₆‖ ≤ 1) :
    ∀ {I : Type} [LinearOrder I] [Fintype I] {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)),
    ∀ {V : Type} (ix : I → V) (_ : Function.Injective ix) (p : ℕ) [Fact p.Prime]
      [NormedAlgebra ℚ_[p] L]
      (P : I → (markedShort ((M true).c₄/12) ((M true).c₆/216)).Point) (n : ℕ)
      (_ : chosenJinFixedFrame L (M true) p P n),
    ∃ pt : V → L, (∀ i, ‖pt (ix i)‖ ≤ ((p:ℝ)^6)⁻¹) ∧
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
    ∀ {U G A : Type} [AddCommGroup G] (π : I → G →+ Bs true) (R Q : G) (_ : N • Q = R)
      (_ : ¬ p ∣ N) (τ : A → F →ₐ[K] L)
      [∀ v, ((Ms true).map (τ v).toRingHom).IsElliptic]
      (cut : ℕ) (poles : I → Bs true)
      (_ : ∀ i, φs true (π i R) = weierstrassBasePoint (markedShort ((M true).c₄/12) ((M true).c₆/216)) F ((n:ℤ) • P i)),
    let g := fun v => (τ v).toRingHom
    let inc := fun v => (rankArchDiskLong (Ds true) (g v) ((Ms true).map (g v)) (h₁ true) (h₂ true) (h₃ true)
      (by rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄ (Ms true)])
      (by rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆ (Ms true)])).comp (φs true).toAddMonoidHom
    ∃ H : ∀ v, AddSubgroup ((Ms true).map (g v)).toAffine.Point,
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
  intro I _ _ d idx V ix inj p _ _ P n frame
  obtain ⟨pt,hz,disks⟩ := entry75JinUniformDisk (M true) p P n frame
  have eq : ∀ i, Function.extend ix pt (fun _ => 0) (ix i) = pt i := fun i => inj.extend_apply _ _ i
  refine ⟨Function.extend ix pt (fun _ => 0),fun i => by rw [eq]; exact hz i,?_⟩
  filter_upwards [entry75JinShiftedBase (fun b => (M b).c₄/12) (fun b => (M b).c₆/216) D jin S M (fun _ => rfl) (fun _ => rfl) integral idx] with m rows
  intro k hk N F _ _ _ _ _ e Ds Ms h h₁ h₂ h₃ h₄ h₆ _ _ Bs _ _ labs φs
  obtain ⟨β,law,run⟩ := rows k hk e Bs labs φs
  refine ⟨β,law,?_⟩
  intro U G A _ π R Q hQ cop τ _ cut poles base g inc
  obtain ⟨W,T,H,param,hw,flow,he,hR⟩ :=
    disks τ π R (φs true).toAddMonoidHom base
      (fun v => (Ms true).map (g v)) (fun _ => rfl)
      (fun v => by change g v (Ds true).a₄ = _; rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄ (Ms true)])
      (fun v => by change g v (Ds true).a₆ = _; rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆ (Ms true)])
  refine ⟨H,?_⟩
  exact run (U:=U) (L':=fun _ => L) π R Q hQ p cop g (fun _ => W) (fun _ => T) ix
    (fun _ => Function.extend ix pt (fun _ => 0)) cut H param poles
    (fun v z => congrArg norm ((τ v).commutes z)) hw flow (fun _ i => by rw [eq]; exact hz i) he
    (fun v i => by rw [eq]; exact hR v i)
#print axioms entry75JinUniformFrame
end Q484.HeightGrid
