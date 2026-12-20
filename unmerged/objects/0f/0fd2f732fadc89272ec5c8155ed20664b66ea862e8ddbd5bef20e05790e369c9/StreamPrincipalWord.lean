import Q484.SignedFull.DirectJetSingleWordSize
import Q484.Smooth.FlattenDigits
namespace Q484.CompareFull
open Q484.MovingCompare Q484.Local NumberField
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

set_option backward.isDefEq.respectTransparency true
theorem streamPrincipalWord {k d N : ℕ} [NeZero N] {β G K σ : Type}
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
    {costL archL archR W : ℝ} {u n l h m₂ : ℕ}
    (env : jointEnvelope (fun z => ∃ a i j, (raw a * U) i j = z) costL)
    (ha : ∀ (ψ : K →+* ℂ) a i j, ‖ψ ((raw a * U) i j)‖ ≤ (2:ℝ)^archL) :
    let len := h*(3*2^h)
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
    ∀ (encode : Fin (n*l) × Bool → ((Fin h → ℤ) ⊕ Finset (Fin h)) → SingleAlphabet (Fin k × β) d m),
    (∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
      ∃ d' : Fin h → ℤ, digits a j = (digitLetters m₂ d').map (encode a)) →
    Nonempty (WordSize (n:=n) (l:=l) x
      (singleLetters B (Subtype P) (fun _ a => raw a * U) (jetRight χ q full J J₀ v ζ P m))
      digits W ((2:ℝ)^W)) := by
  intro len T den B Rows hd harch hcost hw x digits encode hrep
  let clipped := fun a j => if |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ then digits a j else []
  have hl : ∀ a j, (clipped a j).length ≤ len := by
    intro a j
    unfold clipped
    split
    · rename_i hj
      obtain ⟨d',he⟩ := hrep a j hj
      rw [he,List.length_map,digitLetters_length]
    · exact Nat.zero_le _
  obtain ⟨w⟩ := jet_single_word_size (n:=n) (l:=l) (u:=u) (len:=len)
    (archR:=archR) (W:=W) χ q full J J₀ v ζ P m hχ hroot hdv hall hb hc raw U env ha
    hd harch hcost hw x clipped hl
  refine ⟨⟨w.J,w.hJ,w.length,w.size,w.hsize,?_,?_,?_,w.hB,w.hJlog⟩⟩
  · intro a j hj
    simpa only [clipped,if_pos hj] using w.hlen a j hj
  · intro a j hj
    simpa only [clipped,if_pos hj] using w.hden a j hj
  · intro a j hj
    simpa only [clipped,if_pos hj] using w.hall a j hj

#print axioms streamPrincipalWord
end Q484.CompareFull
