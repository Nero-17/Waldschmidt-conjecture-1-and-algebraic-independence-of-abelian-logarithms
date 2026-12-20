import Q484.SignedFull.DirectSingleWave
import Q484.SignedFull.SingleWordSizeRows22
import Q484.SignedFull.SingleRankRows22
namespace Q484.CompareFull
open Q484.Smooth Q484.MovingCompare Q484.HeightGrid.Direct Q484.Local NumberField
open scoped Classical NumberField
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
variable {k d m slots J : ℕ} {β I G K : Type} [Field K] [NumberField K]
  [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
local notation "R" => (Fin k × β)
local notation "F" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (R → G)) × (R → JetIndex d J)))


def single_word_stream_rows22
    (raw : (Fin k × β) × BoundedFrequency d m → Matrix F F K) (U : Matrix F F K)
    (right : UnitSign → Matrix Rows Rows K)
    {costL costR archL archR W : ℝ} {u len level degree c : ℕ} {R₀ radius prec : ℝ}
    (env : jointEnvelope (fun z => ∃ a i j, (raw a * U) i j = z) costL)
    (hall : ∀ (σ : K →+* ℂ) a i j, ‖σ ((raw a * U) i j)‖ ≤ (2:ℝ)^archL)
    {D : Ideal (𝓞 K)} (hD : D ≠ ⊥) (hlog : normalizedLogNorm D ≤ costR)
    (hden : ∀ a i j, IdealClears D (right a i j))
    (harch : ∀ (σ : K →+* ℂ) a i j, ‖σ (right a i j)‖ ≤ (2:ℝ)^archR)
    {L : Type} [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K]
    [FiniteDimensional L K] [IsGalois L K] [Fintype (K ≃ₐ[L] K)]
    (w : RawOrbitWave L u level degree c len W radius prec R₀
      (singleLetters T Y (fun r a => raw (r,a)) right))
    (hr : 0 < R₀)
    (hU : ((1-U).rank:ℝ) * R₀^31 ≤ (Fintype.card F:ℝ) * (2*(c:ℝ)))
    (hcost : (len:ℝ)*(costL+costR) ≤ W*Real.log 2)
    (hw : (len:ℝ)*((u:ℝ)+max (max archL archR) 0+1) ≤ W) :
    OrbitStream (fun _ : K ≃ₐ[L] K => False) u level degree W radius prec := by
  let Z := singleLetters T Y (fun r a => raw (r,a) * U) right
  have hs := single_word_size_rows22 T Y raw U right env hall hD hlog hden harch w.hd hcost hw
    w.x w.digits w.hlen
  have rank := directSingleRankRows22 T Y raw U right hr.le hU
  exact DirectOrbitWave.streamOfLetters Z
    (RawOrbitWave.correctLetters _ Z w hr rank (Classical.choice hs))

#print axioms single_word_stream_rows22
end
end Q484.CompareFull

