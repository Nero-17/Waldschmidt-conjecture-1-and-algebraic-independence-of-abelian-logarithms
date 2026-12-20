import Q484.JointCrystal.Entry75JinShiftedLabel
import Q484.HeightFull.ChosenSignedPointPeriod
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
include labs φs in
theorem entry75JinShiftedSlope
    (h₁ : ∀ b, (Ds b).a₁ = 0) (h₂ : ∀ b, (Ds b).a₂ = 0) (h₃ : ∀ b, (Ds b).a₃ = 0)
    (h₄ : ∀ b, (Ds b).a₄ = -(Ms b).c₄/48) (h₆ : ∀ b, (Ds b).a₆ = -(Ms b).c₆/864)
    (S : Entry75JinSelection g₂ g₃ D jin)
    (e : F →+* D) (same : ((Ds true).map e).toAffine = (markedShort g₂ g₃).baseChange D) :
    ∃ β : (Ds true).Point → F, JetModelSlopeLaw D₀ M (centerRestrict N
      (gridModelEquiv (Ms true).toAffine D₀ (h₁ true) (h₂ true) (h₃ true) (h₄ true) (h₆ true))) β := by
  obtain ⟨u,ker,coord,surj⟩ := entry75JinLogShort g₂ g₃ D jin S D₀ e same
  obtain ⟨v,hk,hc,hs⟩ := entry75JinShiftedLong D₀ M (h₁ true) (h₂ true) (h₃ true) (h₄ true)
    (h₆ true) ((algebraMap D ℂ).comp e) (jinLogPeriods S.data.periods) u ker coord surj
  have card : Nat.card (killedBy N (Ds true).Point) = N^2 := by
    rw [Nat.card_congr ((centerRestrict N φ).symm.trans lab).toEquiv,
      Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  exact jetModelSlope_periodPair D₀ M _ (Nat.pos_of_ne_zero (NeZero.ne N)) card
    ((algebraMap D ℂ).comp e) (jinLogPeriods S.data.periods) v hk hc hs
#print axioms entry75JinShiftedSlope
end Q484.HeightGrid
