import Q484.JointCrystal.Entry75JinShiftedPeriods
import Q484.JointCrystal.Entry75JinShiftedLong
import Q484.JointCrystal.Entry75JinLogShort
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
    {N : ℕ} [NeZero N]
    (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
    (φs : ∀ b, Bs b ≃+ (Ds b).Point)
local notation "M" => (Ms true)
local notation "D₀" => (Ds true)
local notation "B" => (Bs true)
local notation "lab" => (labs true)
local notation "φ" => (φs true)
theorem entry75JinShiftedLabel
    (h₁ : ∀ b, (Ds b).a₁ = 0) (h₂ : ∀ b, (Ds b).a₂ = 0) (h₃ : ∀ b, (Ds b).a₃ = 0)
    (h₄ : ∀ b, (Ds b).a₄ = -(Ms b).c₄/48) (h₆ : ∀ b, (Ds b).a₆ = -(Ms b).c₆/864)
    (β : (Ds true).Point → F) (law : JetModelSlopeLaw D₀ M (centerRestrict N
      (gridModelEquiv (Ms true).toAffine D₀ (h₁ true) (h₂ true) (h₃ true) (h₄ true) (h₆ true))) β)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : F →+* L) (S : Entry75JinSelection g₂ g₃ D jin)
    (e : F →+* D) (same : ((Ds true).map e).toAffine = (markedShort g₂ g₃).baseChange D)
    (pos : 0 < N) (cop : ¬ p ∣ N)
    {I : Type} [LinearOrder I] [Fintype I]
    {G : Type} [AddCommGroup G] (π : I → G →+ B) (R Q : G) (hQ : N • Q = R)
    {d₀ : ℕ} (idx : Fin d₀ ≃ Col I (PairIndex I))
    [((Ms true).map g).IsElliptic] (W T : PowerSeries L)
    (integ : ∀ b, ‖g (Ms b).a₁‖ ≤ 1 ∧ ‖g (Ms b).a₂‖ ≤ 1 ∧ ‖g (Ms b).a₃‖ ≤ 1 ∧
      ‖g (Ms b).a₄‖ ≤ 1 ∧ ‖g (Ms b).a₆‖ ≤ 1)
    (hw : LongWEquation ((Ms true).map g) W)
    (hflow : derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField ((Ms true).map g) W))
    {V : Type} (ix : I → V) (pt : V → L) (cut : ℕ)
    (hz : ∀ j, ‖pt (ix j)‖ ≤ ((p:ℝ)^6)⁻¹)
    (H : AddSubgroup ((Ms true).map g).toAffine.Point) (param : parameterDisk p L ≃+ H)
    (he : ∀ q : parameterDisk p L, (param q).val = longGroupPoint ((Ms true).map g) W T q.val) :
    let s4 : g (Ds true).a₄ = -((Ms true).map g).c₄/48 := by rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : g (Ds true).a₆ = -((Ms true).map g).c₆/864 := by rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := (rankArchDiskLong D₀ g ((Ms true).map g) (h₁ true) (h₂ true) (h₃ true) s4 s6).comp (φs true).toAddMonoidHom
    (∀ j, inc (π j R) = longGroupPoint ((Ms true).map g) W T (pt (ix j))) →
    ∃ r : I → ZMod N × ZMod N,
    (∀ j, rankArchTorusRow (π j) (H.comap inc) Q = QuotientAddGroup.mk' (H.comap inc) ((labs true).symm (r j)).val) ∧
    ∀ (c : PairIndex I → ZMod N) (b : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
      (y : Multiplicative (Fin d₀ → ZMod N)) (poles : I → B),
    let w := rankArchShift idx r c (fun _ a _ => b a) y
    curveBoxPointKeep idx (labs false) lab (fun j => π j Q) poles y.toAdd →
    curveBoxPointKeep idx (labs false) lab 0 0 w.toAdd →
    ∀ j, localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (g (entry75JinAtomicPure Ds Bs labs φs idx p (fun i => π i Q) y j))
      (MvPolynomial.eval pt (MvPolynomial.map g
        (entry75JinAtomicApprox Ds Bs labs φs idx p β ((Ms true).c₄/12) ix cut w j))) := by
  intro s4 s6 inc hR
  obtain ⟨u,ker,coord,surj⟩ := entry75JinLogShort g₂ g₃ D jin S D₀ e same
  obtain ⟨inj,size⟩ := entry75JinShiftedLongSize D₀ M (h₁ true) (h₂ true) (h₃ true) (h₄ true)
    (h₆ true) φ lab g ((algebraMap D ℂ).comp e) (jinLogPeriods S.data.periods) u ker coord surj
  have card : Nat.card (killedBy N (Ds true).Point) = N^2 := by
    rw [Nat.card_congr ((centerRestrict N φ).symm.trans lab).toEquiv,
      Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  exact entry75JinShiftedPeriods g₂ g₃ D jin Ds Ms Bs labs φs h₁ h₂ h₃ h₄ h₆ β law p g S e same
    pos cop card π R Q hQ idx W T integ hw hflow ix pt cut hz H param he inj size hR
#print axioms entry75JinShiftedLabel
end Q484.HeightGrid
