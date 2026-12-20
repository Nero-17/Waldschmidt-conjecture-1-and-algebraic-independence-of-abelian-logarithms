import Q484.JointCrystal.Entry75JinShiftedSlope
import Q484.JointCrystal.Entry75JinShiftedPlaces
namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
open Q484.Curve Q484.Main
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
attribute [local instance] ActionJinModel.group ActionJinModel.comm
variable [Algebra K ℂ] [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)

variable {F L : Type} [NormedField F] [CharZero F] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable [DecidableEq F] [Countable F]

variable (Ds : Bool → WeierstrassCurve.Affine F) (Ms : Bool → WeierstrassCurve F)
    [∀ b, (Ms b).IsElliptic] [∀ b, (Ds b).IsElliptic]
    (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
local notation "M" => (Ms true)
local notation "D₀" => (Ds true)
local notation "B" => (Bs true)
open Filter Q484.Scales Q484.Smooth
include Bs in
theorem entry75JinShiftedAll
    (h₁ : ∀ b, (Ds b).a₁ = 0) (h₂ : ∀ b, (Ds b).a₂ = 0) (h₃ : ∀ b, (Ds b).a₃ = 0)
    (h₄ : ∀ b, (Ds b).a₄ = -(Ms b).c₄/48) (h₆ : ∀ b, (Ds b).a₆ = -(Ms b).c₆/864)
    (S : Entry75JinSelection g₂ g₃ D jin)
    (e : F →+* D) (same : ((Ds true).map e).toAffine = (markedShort g₂ g₃).baseChange D) :
    ∀ {I : Type} [LinearOrder I] [Fintype I] {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)),
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    ∀ [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N) (φs : ∀ b, Bs b ≃+ (Ds b).Point),
    ∃ β : (Ds true).Point → F, JetModelSlopeLaw D₀ M (centerRestrict N
      (gridModelEquiv (Ms true).toAffine D₀ (h₁ true) (h₂ true) (h₃ true) (h₄ true) (h₆ true))) β ∧
    ∀ {U V G A : Type} [AddCommGroup G] (π : I → G →+ B) (R Q : G) (_ : N • Q = R)
      (p : ℕ) [Fact p.Prime] (_ : ¬ p ∣ N) {L' : A → Type} [∀ v, NontriviallyNormedField (L' v)]
      [∀ v, CharZero (L' v)] [∀ v, CompleteSpace (L' v)] [∀ v, IsUltrametricDist (L' v)]
      [∀ v, NormedAlgebra ℚ_[p] (L' v)]
      (g : ∀ v, F →+* L' v) [∀ v, ((Ms true).map (g v)).IsElliptic]
      (W T : ∀ v, PowerSeries (L' v)) (ix : I → V) (pt : ∀ v, V → L' v) (cut : ℕ)
      (H : ∀ v, AddSubgroup ((Ms true).map (g v)).toAffine.Point)
      (param : ∀ v, parameterDisk p (L' v) ≃+ H v)
      (poles : I → B),
    let inc := fun v => (rankArchDiskLong D₀ (g v) ((Ms true).map (g v)) (h₁ true) (h₂ true) (h₃ true)
      (by rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄])
      (by rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆])).comp (φs true).toAddMonoidHom
    (∀ v b, ‖g v (Ms b).a₁‖ ≤ 1 ∧ ‖g v (Ms b).a₂‖ ≤ 1 ∧ ‖g v (Ms b).a₃‖ ≤ 1 ∧
      ‖g v (Ms b).a₄‖ ≤ 1 ∧ ‖g v (Ms b).a₆‖ ≤ 1) →
    (∀ v, LongWEquation ((Ms true).map (g v)) (W v)) →
    (∀ v, derivative (PowerSeries.X*T v) = PowerSeries.subst (PowerSeries.X*T v)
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
  filter_upwards [entry75JinShiftedPlaces idx] with m rows
  intro k hk N _ labs φs
  obtain ⟨β,law⟩ := entry75JinShiftedSlope g₂ g₃ D jin Ds Ms Bs labs φs h₁ h₂ h₃ h₄ h₆ S e same
  refine ⟨β,law,?_⟩
  intro U V G A _ π R Q hQ p _ cop L' _ _ _ _ _ g _ W T ix pt cut H param poles inc integ hw flow hz he hR comp
  apply rows k hk (U:=U) Ds Bs labs φs p (fun i => π i Q) poles β ((Ms true).c₄/12) ix cut g pt comp
  intro v
  obtain ⟨r,hr,h⟩ := entry75JinShiftedLabel g₂ g₃ D jin Ds Ms Bs labs φs h₁ h₂ h₃ h₄ h₆ β law
    p (g v) S e same (Nat.pos_of_ne_zero (NeZero.ne _)) cop π R Q hQ idx (W v) (T v) (integ v)
    (hw v) (flow v) ix (pt v) cut (hz v) (H v) (param v) (he v) (hR v)
  exact ⟨r,hr,fun c b y => h c b y poles⟩
#print axioms entry75JinShiftedAll
end Q484.HeightGrid
