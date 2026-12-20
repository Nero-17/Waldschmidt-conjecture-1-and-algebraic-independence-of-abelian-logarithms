import Q484.SignedFull.DirectOrbitWave
import Q484.Local.EnvelopeIdeal
namespace Q484.MovingCompare
open Q484.Smooth Q484.Local
variable {K X Ξ : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]

theorem measured_word_size {n l : ℕ} (x : ℝ) (Z : Ξ → Matrix X X K)
    (digits : Fin (n*l) × Bool → ℤ → List Ξ) {cost arch W : ℝ} {len : ℕ}
    (env : jointEnvelope (fun z => ∃ u i j, Z u i j = z) cost)
    (ha : ∀ (σ : K →+* ℂ) u i j, ‖σ (Z u i j)‖ ≤ (2:ℝ)^arch)
    (hl : ∀ a j, (digits a j).length ≤ len)
    (hcost : (len:ℝ)*cost ≤ W*Real.log 2)
    (harch : ((Fintype.card X:ℝ)*(2:ℝ)^arch+1)^len ≤ (2:ℝ)^W) :
    Nonempty (WordSize (n:=n) (l:=l) x Z digits W ((2:ℝ)^W)) := by
  obtain ⟨D,hd,hn,clear⟩ := jointEnvelope.ideal env
  exact ⟨⟨D,hd,len,(2:ℝ)^arch,by positivity,fun a j _ => hl a j,
    fun _ _ _ u _ i j => clear _ ⟨u,i,j,rfl⟩,
    fun _ _ _ u _ σ i j => ha σ u i j,harch,
    (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)).trans hcost⟩⟩

#print axioms measured_word_size
end Q484.MovingCompare
