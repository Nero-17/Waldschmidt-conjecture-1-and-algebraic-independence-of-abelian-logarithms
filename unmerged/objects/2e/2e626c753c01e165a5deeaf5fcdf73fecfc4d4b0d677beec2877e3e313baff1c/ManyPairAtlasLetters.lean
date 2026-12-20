import Q484.JointCrystal.ManyPairLetter
import Q484.JointCrystal.ManyPairLetterAux
namespace Q484.CompareFull
open Q484.Tensor Q484.Readout
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384


open Q484.JointCrystal Q484.Scales Filter

theorem manyPairAtlasLetters {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k : ℕ} (hk : 0 < k) (d : ℕ) {a c z : ℝ} (ha : 0 ≤ a) (hc : 44 ≤ c) (hz : c+8 ≤ z)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (fixed : ℕ) (C : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let β := Fin ⌈X m ^ 3⌉₊
    let full := collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)
    let J₁ := jetOrder m
    let J₀ := m*⌈R⌉₊^(k+65)
    let H := precision a m (Δ i)
    ∀ {N : ℕ} [NeZero N] {G K : Type}
      [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
      (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
      [Fintype (Subtype P)] [DecidableEq (Subtype P)]
      (left : BoundedFrequency d m →
        Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam I J) K))
      (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
      (dataW : StreamDirectionData I J K k d) {L : ℕ},
      dataW.degree = fixed → dataW.mass ≤ C →
      (∀ u i j, (left u i j).totalDegree ≤ L) →
      (∀ s, Function.Injective (χ s)) → ζ ^ N = 1 →
      (∀ (σ : K →ₐ[ℚ] ℂ) u i, ∑ j, nodeMass σ 1 (left u i j) ≤ (2:ℝ)^(H*R^c)) →
      (L:ℝ) ≤ H*R^(c-1) →
      let Y := Subtype P × ((RetainedBox full m J₁ × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
      let deg := max L ((J₁+full.card*(m-1))*dataW.degree)
      let letters := modelReplacement P full m J₁ J₀ (fun _ => left) dataW.coeff χ ζ q
      Fintype.card Y ≤ 2^(auxU k m/2) →
      (deg:ℝ) ≤ H*R^z ∧ (∀ l i j, (letters l i j).totalDegree ≤ deg) ∧
      ∀ (σ : K →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass σ 1 (letters l i j) ≤ (2:ℝ)^(H*R^z) := by
  filter_upwards [manyPairLetterAux scale hk d ha hc fixed (Fintype.card (MarkParam I J)) C] with i run
  intro m R β full J₁ J₀ H N _ G K _ _ _ _ _ P _ _ left χ ζ q dataW L hfix hmass hd hχ hζ hm hl Y deg letters hy
  obtain ⟨hR,hs,ht,hC,hf,hj,hg,hv,hT,more⟩ := run
  obtain ⟨hY,hdeg,hdeg'⟩ := more (Fintype.card Y) L
    (hy.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 2))) hl
  rw [← hfix] at hf hdeg hdeg'
  have hp : 0 ≤ H := by unfold H precision; positivity
  exact manyPairLetter P full m J₁ J₀ (fun _ => left) χ ζ q dataW (fun _ => hd) hχ hζ
    (by positivity : 0 ≤ (2:ℝ)^(H*R^c)) (fun σ _ => hm σ) hp hR hz le_rfl hs ht
    (hmass.trans hC) hf hj hg hv hT hY hdeg hdeg'

#print axioms manyPairAtlasLetters
end
end Q484.CompareFull
