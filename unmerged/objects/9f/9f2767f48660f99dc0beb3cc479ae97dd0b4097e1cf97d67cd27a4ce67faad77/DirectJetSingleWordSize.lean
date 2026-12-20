import Q484.CompareFull.JetDen
import Q484.SignedFull.DirectSingleWordSize

namespace Q484.CompareFull
open Q484.MovingCompare Q484.Local NumberField
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

set_option backward.isDefEq.respectTransparency true
theorem jet_single_word_size {k d N : ℕ} [NeZero N] {β G K σ : Type}
    [Fintype β] [DecidableEq β] [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Fintype σ] [DecidableEq σ]
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (full : Finset σ) (J J₀ : ℕ)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (ζ : K)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [DecidableEq (Subtype P)] [Fintype (Subtype P)] (m : ℕ) {c₀ : ℕ} {b : ℝ}
    (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1)
    (hdv : ∀ i j, (c₀:K)*v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ b) (hb : 0 ≤ b) (hc : 0 < c₀)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (U : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {costL archL archR W : ℝ} {u len n l : ℕ}
    (env : jointEnvelope (fun z => ∃ a i j, (raw a * U) i j = z) costL)
    (ha : ∀ (ψ : K →+* ℂ) a i j, ‖ψ ((raw a * U) i j)‖ ≤ (2:ℝ)^archL) :
    let T := J + full.card * (m-1)
    let den := Fintype.card (Fin k × β → G) * c₀ ^ T * T.factorial
    let B := RetainedBox full m J
    let Rows := Subtype P × ((B × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    Fintype.card Rows ≤ 2^(u/2) →
    (1 + Fintype.card ↥(allSelections (Fin k) (β × Fin d)) * (Fintype.card σ : ℝ) *
      b * (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ T ≤ (2:ℝ)^archR →
    (len:ℝ)*(costL+Real.log (den:ℝ)) ≤ W*Real.log 2 →
    (len:ℝ)*((u:ℝ)+max (max archL archR) 0+1) ≤ W →
    ∀ (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List (SingleAlphabet (Fin k × β) d m)),
    (∀ a j, (digits a j).length ≤ len) →
    Nonempty (WordSize (n:=n) (l:=l) x
      (singleLetters B (Subtype P) (fun _ a => raw a * U) (jetRight χ q full J J₀ v ζ P m))
      digits W ((2:ℝ)^W)) := by
  intro T den B Rows hd harch hcost hw x digits hlen
  have hp : 0 < den := by
    unfold den
    exact Nat.mul_pos (Nat.mul_pos Fintype.card_pos (pow_pos hc _)) (Nat.factorial_pos _)
  obtain ⟨hden,hbound⟩ := jetDen χ q full J J₀ v ζ P m hχ hroot hdv hall hb
  exact single_word_size B (Subtype P) raw U (jetRight χ q full J J₀ v ζ P m)
    env ha (natCast_span_ne_bot hp) (by rw [normalizedLogNorm_natCast]) hden
    (fun ψ a i j => (hbound a ψ i j).trans harch) hd hcost hw x digits hlen

#print axioms jet_single_word_size
end Q484.CompareFull
