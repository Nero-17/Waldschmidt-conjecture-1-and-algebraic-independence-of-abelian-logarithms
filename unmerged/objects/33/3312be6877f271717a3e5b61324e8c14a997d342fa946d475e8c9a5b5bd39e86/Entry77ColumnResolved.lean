import Q484.Upper.BoxResolvedLocal
import Q484.JointCrystal.CurveBoxProduct
import Q484.Crystal.Columns
namespace Q484.Katz
open Q484.Upper Q484.Crystal Q484.JointCrystal
open Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.Readout
open Q484.MovingCompare Q484.Scales Q484.Criterion Q484.Corners Filter
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option diagnostics false
set_option pp.maxSteps 2000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192


theorem entry77ColumnResolved {seq stage : ℕ → ℕ} {j b₀ : ℕ}
    [Fintype (Col Empty Empty)]
    (hb : b₀ = 100*9^j*j) (hs : ∀ᶠ i in atTop, stage i < 9^j)
    (scale : PaperScale seq (fun i => degree b₀ i (stage i)))
    (hj : 2 ≤ j) (B₁ : ℝ) (hpos : 0 ≤ B₁)
    (C z exponent : ℝ) (hz : 41 ≤ z) (he₀ : 3*z+4 ≤ exponent) :
    let a₀ := 1/(b₀:ℝ)
    ∀ᶠ i in atTop, ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ 9^j →
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let f := ⌈X M^3⌉₊^j
    let N := M^j
    let m := 9^j*f
    let s := gridS j M
    let x := gridY M
    let J := jetOrder M
    let b := 9^j
    let β := Fin ⌈X M^3⌉₊
    let k := j*(⌈X M^3⌉₊*9)
    let J₀ := M*⌈R⌉₊^(j+65)
    let p := precision a₀ M (degree b₀ i (stage i))
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]
    {G : Type} [Nonempty β]
    [Group G] [Fintype G] [DecidableEq G] 
    [NeZero N]
    (Sg : AddSubgroup ((Fin j → Col Empty Empty) → ZMod N))
    (A' : Matrix (Fin j → Col Empty Empty) (Fin n₀) ℤ) (enum : Fin b ≃ (Fin j → Col Empty Empty))
    (P₀ : (↥(allSelections (Fin j) (β × Fin 9)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (B' : Matrix (Fin n₀) (Fin j → Col Empty Empty) ℤ) (hBA : B' * A' = 1),
    let d₀ := (Sg ⊔ (ColumnMap N A').range).index
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin 9))ᶜ)
    let W₀ := (Fin j × β → JetIndex 9 J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := (Fin (m*s) × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    ∀     (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (ha : ∀ t z, ∀ a ∈ digits t z, ∃ l, boundedLetter M l ∧ (t,l) = a)
    (res : BoxResolution (k := k) (m := M) (J := J) (J₀ := J₀) (G := G)
      Sg P₀ (orbitEmbedding τ g).toRingHom ((2:ℝ)^(-3*p)) Z A' enum (degree b₀ i (stage i)) a₀ C z R)
    (corr : Matrix X X K) {power : ℕ} (hpower : 3 ≤ power)
    (hcorr : ((1-corr).rank:ℝ)*R^power ≤ Fintype.card X*B₁)
    {H₀ : ℕ} (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H₀)
    {W₂ : Type} [Fintype W₂] (idx₂ : ((Fin j → Fin N) × (W₂ × JetIndex (fullᶜ).card J)) ≃ Fin H₀)
    (heq : Fintype.card W * N^k = Fintype.card W₂ * N^j)
    (hH : 0 < H₀) (hsize : H₀*N^m ≤ 2^(A/2)) (hX₀ : Fintype.card X = H₀*N^m)
    {a : ℕ} (ha' : 0 < a) (data : Fin a ≃ sliceData H₀ m N s)
    (hlen : ∀ t z, (digits t z).length ≤ j*(3*2^j)),
    (∀ t y, |A' y t| ≤ (2:ℤ)^Q484.Scales.count b₀ i (stage i)) →
    degree b₀ i (stage i) ≤ d₀ →
    let budget := (M:ℝ)*R^exponent
    let height := p + 3*(M:ℝ)^10
    let stage := A
    let rank := coordinateRank H₀ m N s x ((Fintype.card X : ℝ)/R^10)
    ∃ cap : ℕ, ∃ v : OrbitLetters τ g x (fun a => Z a * corr) digits,
      0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
      0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
      v.digitError ≤ 2^(-(7/4:ℝ)*p) ∧
      (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
        (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
          ((digits t z).map v.cost).sum ≤ cap) ∧
      LetterVolume (m*s) a stage (Fintype.card v.A) (Fintype.card v.I)
        (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap)) := by



  intro a₀
  have hb₀ : 0 < b₀ := by rw [hb]; positivity
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  have run₁ := boxResolvedLocal scale (by decide : 0 < 9) hj B₁ hpos C z a₀ exponent hz ha₀ he₀
  have run₂ := curveBoxProduct (κ:=Fin j → Col Empty Empty) (by positivity : 0 < 9^j) (by omega : 0 < j) hb hs
  refine Filter.Eventually.mono (q := fun i => ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ 9^j →
          let M := seq i
          let R := smoothR M
          let A := auxU j M
          let f := ⌈X M^3⌉₊^j
          let N := M^j
          let m := 9^j*f
          let s := gridS j M
          let x := gridY M
          let J := jetOrder M
          let b := 9^j
          let β := Fin ⌈X M^3⌉₊
          let k := j*(⌈X M^3⌉₊*9)
          let J₀ := M*⌈R⌉₊^(j+65)
          let p := precision a₀ M (degree b₀ i (stage i))
          ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
          [Algebra F K] [IsScalarTower ℚ F K]
          {G : Type} [Nonempty β]
          [Group G] [Fintype G] [DecidableEq G] 
          [NeZero N]
          (Sg : AddSubgroup ((Fin j → Col Empty Empty) → ZMod N))
          (A' : Matrix (Fin j → Col Empty Empty) (Fin n₀) ℤ) (enum : Fin b ≃ (Fin j → Col Empty Empty))
          (P₀ : (↥(allSelections (Fin j) (β × Fin 9)) → ZMod N) → Prop)
          [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
          (B' : Matrix (Fin n₀) (Fin j → Col Empty Empty) ℤ) (hBA : B' * A' = 1),
          let d₀ := (Sg ⊔ (ColumnMap N A').range).index
          let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin 9))ᶜ)
          let W₀ := (Fin j × β → JetIndex 9 J₀)
          let W := (P₁ → ZMod N) × W₀
          let full := collapsedFull P₁ (Fin j → β)
          let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
          let Ξ := (Fin (m*s) × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
          ∀     (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
          (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
          (ha : ∀ t z, ∀ a ∈ digits t z, ∃ l, boundedLetter M l ∧ (t,l) = a)
          (res : BoxResolution (k := k) (m := M) (J := J) (J₀ := J₀) (G := G)
            Sg P₀ (orbitEmbedding τ g).toRingHom ((2:ℝ)^(-3*p)) Z A' enum (degree b₀ i (stage i)) a₀ C z R)
          (corr : Matrix X X K) {power : ℕ} (hpower : 3 ≤ power)
          (hcorr : ((1-corr).rank:ℝ)*R^power ≤ Fintype.card X*B₁)
          {H₀ : ℕ} (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H₀)
          {W₂ : Type} [Fintype W₂] (idx₂ : ((Fin j → Fin N) × (W₂ × JetIndex (fullᶜ).card J)) ≃ Fin H₀)
          (heq : Fintype.card W * N^k = Fintype.card W₂ * N^j)
          (hH : 0 < H₀) (hsize : H₀*N^m ≤ 2^(A/2)) (hX₀ : Fintype.card X = H₀*N^m)
          {a : ℕ} (ha' : 0 < a) (data : Fin a ≃ sliceData H₀ m N s)
          (hlen : ∀ t z, (digits t z).length ≤ j*(3*2^j)),
          (∀ t y, |A' y t| ≤ (2:ℤ)^Q484.Scales.count b₀ i (stage i)) →
          degree b₀ i (stage i) ≤ d₀ →
          let budget := (M:ℝ)*R^exponent
          let height := p + 3*(M:ℝ)^10
          let stage := A
          let rank := coordinateRank H₀ m N s x ((Fintype.card X : ℝ)/R^10)
          ∃ cap : ℕ, ∃ v : OrbitLetters τ g x (fun a => Z a * corr) digits,
            0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
            0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
            v.digitError ≤ 2^(-(7/4:ℝ)*p) ∧
            (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
              (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
                ((digits t z).map v.cost).sum ≤ cap) ∧
            LetterVolume (m*s) a stage (Fintype.card v.A) (Fintype.card v.I)
              (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap))) (run₁.and run₂) ?_
  rintro i ⟨loc,prod⟩
  intro n₀ hn hdim₀ M R A f N m s x J b β k J₀ p K F _ _ _ _ _ _ G _ _ _ _ _ Sg A' enum P₀ _ _ B' hBA
  intro d₀ P₁ W₀ W full X Ξ τ g Z digits ha res
  intro corr power hpower hcorr H₀ idx W₂ _ idx₂ heq hH hsize hX₀ a ha' data hlen hA hindex
  exact loc n₀ hn hdim₀ (K:=K) (F:=F) (G:=G) (ι:=Fin j → Col Empty Empty)
    Sg A' enum P₀ B' hBA τ g Z digits ha res corr (power:=power) hpower hcorr (H₀:=H₀) idx
    (W₂:=W₂) idx₂ heq hH hsize hX₀ ha' data hlen ((prod A' B' hdim₀ hBA hA enum).2 d₀ hindex)
#print axioms entry77ColumnResolved
end Q484.Katz
