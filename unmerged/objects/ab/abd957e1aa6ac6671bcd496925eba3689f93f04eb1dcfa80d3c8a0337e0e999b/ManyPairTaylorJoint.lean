import Q484.JointCrystal.ManyPairAtlasJoint
import Q484.SingleCrystal.ManyPairTaylorSmall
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


open Q484.Local Q484.Mixed Q484.Arch Q484.Height.MarkedProjection NumberField
variable {ι I J L : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype J] [DecidableEq J]
  {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter ι) (emb : ι × Fin 5 → MarkParam I J)
  [Field L] [NumberField L] (g₂ : Option ι × Fin 2 → L)
local notation "Labels" => (fun _ : Option ι × Fin 2 => Empty)

open Q484.CrystalFull
theorem manyPairTaylorJoint (A₁ B₁ : Option ι → Polynomial L) (u₁ : L) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k c₀ : ℕ} (hk : 0 < k) (hd₀ : k+75 ≤ c₀+2) {a b z : ℝ} (ha : 0 < a)
    (hb : ((c₀+2+3:ℕ):ℝ)+135 ≤ b) (hz : b+2+8 ≤ z)
    (fixed : ℕ) (C₀ : ℝ) (p e : ℕ) (hp : 1 < p) :
    ∃ E : ℕ, ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let β := Fin ⌈X m ^ 3⌉₊
    let full := collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)
    let J₁ := jetOrder m
    let J₀ := m*⌈R⌉₊^(k+65)
    let H := precision a m (Δ i)
    let B := H*R^b
    let cost := H*R^(c₀:ℝ)
    let order := ⌈H*R^((c₀:ℝ)+2)⌉₊
    ∀ [Nonempty β] {N : ℕ} [NeZero N] {G K W : Type}
      [Field K] [NumberField K] [Algebra L K] [Group G] [Fintype G] [DecidableEq G]
      (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
      [Fintype (Subtype P)] [DecidableEq (Subtype P)]
      (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
      (dataW : StreamDirectionData I J K k d) (σ₀ : K →ₐ[ℚ] ℂ)
      (f : W → BoundedFrequency d m → MvPolynomial ((Option ι × Fin 2) × Fin 3) L)
      (D₁ b₁ : ℕ)
      (pt : G → Unit → Q484.Height.MarkedProjection.P Labels → K)
      (shift : W → Equiv.Perm G) (except : W → BoundedFrequency d m → Finset G)
      (T : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (adj : W → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (prec height : ℝ),
    let Y := JetIndex d J₀ × G
    let U := Subtype P × ((RetainedBox full m J₁ × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    let e₀ := ⌈height / (Real.log p / Real.log 2)⌉₊
    let e₁ := 2*e₀ + ⌈40*prec / (Real.log p / Real.log 2)⌉₊ + 1
    let arch := (Fintype.card Y : ℝ)*(Real.exp (ballThreshold K)*(p:ℝ)^e₁/(p:ℝ)^e₀)^2
    let q₀ := fun v u => rename (manyPairJetRename ι) (jetManyTransport Prod.fst A₁ B₁ (f v u) u₁ order)
    let poly := fun v u y l => manyPairSymbolicJet (denom Labels) (manyPairSymbolicW h emb K g₂)
        (q₀ v) (pt y) u l
    let π := fun v => productPerm d J₀ (shift v)
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let repl := fun v u => eraseRows (mask v u) (waveShear (π v) (productJet J₀ (poly v u))) *
      (waveShear (π v) T).map (C : K →+* MvPolynomial (MarkParam I J) K) + (adj v u).map C
    let deg := max (J₀*E) ((J₁+full.card*(m-1))*dataW.degree)
    let letters := fun v => modelReplacement P full m J₁ J₀ (fun _ => repl v) dataW.coeff χ ζ q
    dataW.degree = fixed → dataW.mass ≤ C₀ →
    (∀ s, Function.Injective (χ s)) → ζ ^ N = 1 →
    (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (m:ℝ)^e →
    prec ≤ B → height ≤ B → 0 < Fintype.card U → Fintype.card U ≤ 2^(auxU k m/2) →
    0 < b₁ → (D₁:ℝ) ≤ cost → Real.log b₁ ≤ cost →
    (∀ v u, (f v u).totalDegree ≤ D₁) →
    (∀ v u, MvPolynomial.C (b₁:L) * f v u ∈ jetIntegral _ (integralClosure ℤ L).toSubring) →
    (∀ v u (ψ : L →+* ℂ), Real.log (max 1 (simplexMass (MvPolynomial.map ψ (f v u)))) ≤ cost) →
    (∀ y (w : InfinitePlace K) j, ‖w.embedding (ratio (pt y) j)‖ ≤ Real.exp (R^132)) →
    ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(0:ℝ)) →
    (∀ v u i j (τ : K →+* ℂ), ‖τ (adj v u i j)‖ ≤ arch) →
    ∀ v, (deg:ℝ) ≤ H*R^z ∧ (∀ l i j, (letters v l i j).totalDegree ≤ deg) ∧
      ∀ (σ : K →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass σ 1 (letters v l i j) ≤ (2:ℝ)^(H*R^z) := by
  obtain ⟨E,ev⟩ := manyPairAtlasJoint h emb g₂ scale hk (d₀:=c₀+2) hd₀ ha hb hz fixed C₀ p e hp
  refine ⟨E,?_⟩
  filter_upwards [ev,manyPairTaylorSmall A₁ B₁ u₁ scale ha c₀] with i run small
  intro m R β full J₁ J₀ H B cost order _ N _ G K W _ _ _ _ _ _ P _ _ χ ζ q dataW σ₀ f D₁ b₁ pt shift except T adj prec height
  intro Y U e₀ e₁ arch q₀ poly π mask repl deg letters hfix hm hχ hζ hf hp' hh hx hx₀ hpos hD hlog hd hi hc hpt ht hl
  obtain ⟨hdeg,hcoeff⟩ := small f D₁ b₁ hpos hD hlog hd hi hc
  exact run P χ ζ q dataW σ₀ q₀ (fun _ => pt) shift except T adj prec height
    hfix hm hχ hζ hf hp' hh hx hx₀ hdeg hcoeff (fun _ => hpt) ht hl

#print axioms manyPairTaylorJoint
end
end Q484.CompareFull

