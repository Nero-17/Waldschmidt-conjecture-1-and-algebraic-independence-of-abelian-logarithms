import Q484.HeightFull.DirectSingleRank
namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.TraceNext
open scoped Classical Kronecker
set_option maxHeartbeats 2000000
variable {k d m slots J : ℕ} {β I G K : Type} [Field K] [NumberField K]
  [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
local notation "R" => (Fin k × β)
local notation "F" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (R → G)) × (R → JetIndex d J)))
theorem directSingleRankRows22
    (raw : R × BoundedFrequency d m → Matrix F F K) (U : Matrix F F K)
    (right : UnitSign → Matrix Rows Rows K)
    {R₀ : ℝ} {c : ℕ} (hr : 0 ≤ R₀)
    (hu : ((1-U).rank:ℝ) * R₀^31 ≤ (Fintype.card F:ℝ) * (2*(c:ℝ)))
    (z : SingleAlphabet R d m) :
    ((singleLetters T Y (fun r a => raw (r,a)) right z -
      singleLetters T Y (fun r a => raw (r,a) * U) right z).rank : ℝ)*R₀^31 ≤
      (Fintype.card Rows:ℝ)*(2*(c:ℝ)) := by
  rcases z with ⟨r,a⟩ | t
  case inr => simp only [singleLetters,Sum.elim_inr,sub_self,Matrix.rank_zero,Nat.cast_zero,zero_mul]; positivity
  exact directSingleRank T Y (fun w => raw (r,w)) U right hr hu (.inl (r,a))

#print axioms directSingleRankRows22
end Q484.CompareFull

