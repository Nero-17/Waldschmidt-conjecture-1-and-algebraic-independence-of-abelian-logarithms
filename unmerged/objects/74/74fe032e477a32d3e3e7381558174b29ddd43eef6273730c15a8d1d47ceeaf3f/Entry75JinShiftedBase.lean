import Q484.JointCrystal.Entry75JinShiftedAll
import Q484.JointCrystal.Entry75JinShiftedModels
namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
open Q484.Curve Q484.Main
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : Bool → K)
variable [((markedShort (g₂ true) (g₃ true))).IsElliptic]
attribute [local instance] ActionJinModel.group ActionJinModel.comm
variable [Algebra K ℂ] [(((markedShort (g₂ true) (g₃ true)).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    (jin : ActionJinModel (markedShort (g₂ true) (g₃ true)).a₄ (markedShort (g₂ true) (g₃ true)).a₆)

set_option maxHeartbeats 4200000
open Filter Q484.Scales Q484.Smooth
theorem entry75JinShiftedBase (S : Entry75JinSelection (g₂ true) (g₃ true) D jin)
    (M : Bool → WeierstrassCurve K)
    (eq₂ : ∀ b, g₂ b = (M b).c₄/12) (eq₃ : ∀ b, g₃ b = (M b).c₆/216)
    {L : Type} [NormedField L] [Algebra K L]
    (integral : ∀ b, ‖algebraMap K L (M b).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M b).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₆‖ ≤ 1) :
    ∀ {I : Type} [LinearOrder I] [Fintype I] {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)),
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    ∀ {F : Type} [NormedField F] [CharZero F] [DecidableEq F] [Countable F]
    [Algebra K F] (e : F →ₐ[K] D),
    let Ds := fun b => (markedShort (g₂ b) (g₃ b)).baseChange F
    let Ms := fun b => (M b).map (algebraMap K F)
    let h := entry75JinShiftedModels M g₂ g₃ eq₂ eq₃ e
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
      (p : ℕ) [Fact p.Prime] (_ : ¬ p ∣ N) {L' : A → Type} [∀ v, NontriviallyNormedField (L' v)]
      [∀ v, CharZero (L' v)] [∀ v, CompleteSpace (L' v)] [∀ v, IsUltrametricDist (L' v)]
      [∀ v, NormedAlgebra ℚ_[p] (L' v)]
      (g : ∀ v, F →+* L' v) [∀ v, ((Ms true).map (g v)).IsElliptic]
      (W T : ∀ v, PowerSeries (L' v)) (ix : I → V) (pt : ∀ v, V → L' v) (cut : ℕ)
      (H : ∀ v, AddSubgroup ((Ms true).map (g v)).toAffine.Point)
      (param : ∀ v, parameterDisk p (L' v) ≃+ H v)
      (poles : I → Bs true),
    let inc := fun v => (rankArchDiskLong (Ds true) (g v) ((Ms true).map (g v)) (h₁ true) (h₂ true) (h₃ true)
      (by rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄ (Ms true)])
      (by rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆ (Ms true)])).comp (φs true).toAddMonoidHom
    (∀ v z, ‖g v (algebraMap K F z)‖ = ‖algebraMap K L z‖) →
    (∀ v, LongWEquation ((Ms true).map (g v)) (W v)) →
    (∀ v, PowerSeries.derivative ((PowerSeries.X : PowerSeries (L' v))*T v) = PowerSeries.subst ((PowerSeries.X : PowerSeries (L' v))*T v)
      (longField ((Ms true).map (g v)) (W v))) →
    (∀ v j, ‖pt v (ix j)‖ ≤ ((p:ℝ)^6)⁻¹) →
    (∀ v (q : parameterDisk p (L' v)), (param v q).val = longGroupPoint ((Ms true).map (g v)) (W v) (T v) q.val) →
    (∀ v j, inc v (π j R) = longGroupPoint ((Ms true).map (g v)) (W v) (T v) (pt v (ix j))) →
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
          (MvPolynomial.eval (pt v) (MvPolynomial.map (g v) (approx (shift v y) w)))) ∧
        ∀ J : ℕ,
        let deleted := Fintype.card (JetIndex d J) * (Fintype.card G' / ⌊R'⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R'^31 ≤ Fintype.card (JetIndex d J × G') := by
  intro I _ _ d idx
  filter_upwards [entry75JinShiftedAll (g₂ true) (g₃ true) D jin S idx] with m rows
  intro k hk N F _ _ _ _ _ e Ds Ms h h₁ h₂ h₃ h₄ h₆ _ _ Bs _ _ labs φs
  obtain ⟨β,law,run⟩ := rows k hk Ds Ms Bs h₁ h₂ h₃ h₄ h₆ e.toRingHom (h.2.2.2.2.2 true) labs φs
  refine ⟨β,law,?_⟩
  intro U V G A _ π R Q hQ p _ cop L' _ _ _ _ _ g _ W T ix pt cut H param poles inc hn
  exact run (U:=U) π R Q hQ p cop g W T ix pt cut H param poles
    (entry75JinShiftedIntegral M integral g hn)
#print axioms entry75JinShiftedBase
end Q484.HeightGrid
