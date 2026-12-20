import Q484.JointCrystal.ManyPairAtlasPoly
import Q484.JointCrystal.ManyPairAtlasLetters
import Q484.JointCrystal.ManyPairAtlasRepl
import Q484.JointCrystal.ManyPairAtlasScale
import Q484.JointCrystal.ManyPairAtlasDim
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

theorem manyPairAtlasJoint {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k d₀ : ℕ} (hk : 0 < k) (hd₀ : k+75 ≤ d₀) {a b z : ℝ} (ha : 0 < a)
    (hb : ((d₀+3:ℕ):ℝ)+135 ≤ b) (hz : b+2+8 ≤ z)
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
    let M := ⌈H*R^((d₀+1:ℕ):ℝ)⌉₊
    let D := ((1+1) * (1+1+2) + 2) * (M+1)
    let bound := Real.exp (((↑(1+1:ℕ):ℝ) * (3 + Real.log 1) + 2) * M) * Real.exp (0 * H) + 2
    ∀ [Nonempty β] {N : ℕ} [NeZero N] {G K W : Type}
      [Field K] [NumberField K] [Algebra L K] [Group G] [Fintype G] [DecidableEq G]
      (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
      [Fintype (Subtype P)] [DecidableEq (Subtype P)]
      (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
      (dataW : StreamDirectionData I J K k d) (σ₀ : K →ₐ[ℚ] ℂ)
      (q₀ : W → BoundedFrequency d m → MvPolynomial (Unit × Q484.Height.MarkedProjection.P Labels) L)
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
    let poly := fun v u y l => manyPairSymbolicJet (denom Labels) (manyPairSymbolicW h emb K g₂)
        (fun _ : Unit => q₀ v u) (pt y) () l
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
    (∀ v u, (q₀ v u).totalDegree ≤ D) →
    (∀ v u (ψ : L →+* ℂ) j, ‖ψ ((q₀ v u).coeff j)‖ ≤ bound) →
    (∀ y (w : InfinitePlace K) j, ‖w.embedding (ratio (pt y) j)‖ ≤ Real.exp (R^132)) →
    ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(0:ℝ)) →
    (∀ v u i j (τ : K →+* ℂ), ‖τ (adj v u i j)‖ ≤ arch) →
    ∀ v, (deg:ℝ) ≤ H*R^z ∧ (∀ l i j, (letters v l i j).totalDegree ≤ deg) ∧
      ∀ (σ : K →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass σ 1 (letters v l i j) ≤ (2:ℝ)^(H*R^z) := by
  obtain ⟨E,polyEv⟩ := manyPairAtlasPoly h emb g₂ scale hk hd₀ ha.le hb
  refine ⟨E,?_⟩
  have hb' : 44 ≤ b := by linarith [Nat.cast_nonneg (α:=ℝ) (d₀+3)]
  filter_upwards [polyEv,manyPairAtlasScale scale k p e ha (show 1 ≤ b by linarith),
    manyPairAtlasLetters (I:=I) (J:=J) scale hk d ha.le (show 44 ≤ b+2 by linarith) hz fixed C₀]
    with i polyRun sc letterRun
  intro m R β full J₁ J₀ H B M D bound _ N _ G K W _ _ _ _ _ _ P _ _ χ ζ q dataW σ₀ q₀ pt shift except T adj prec height
  intro Y U e₀ e₁ arch poly π mask repl deg letters hfix hm hχ hζ hf hp' hh hx hx₀ hd hcoeff hpt ht hl v
  obtain ⟨hB,hR,hU,_,heq,hle,hfield⟩ := sc
  letI : NeZero k := ⟨hk.ne'⟩
  have hi : (Fintype.card Y:ℝ) ≤ (2:ℝ)^B := manyPairAtlasDim hx hx₀ hU
  have run := fun u y σ => polyRun (q₀ v u) (pt y) σ (hd v u) (hcoeff v u) (hpt y)
  have rep := fun u => manyPairAtlasRepl (poly v u) σ₀ (π v) (mask v u) T (adj v u)
    hp hB hR hh hp' (hfield K hf) hi (D:=J₀*E) (fun σ y => (run u y σ).2) ht (hl v u)
  refine letterRun P (repl v) χ ζ q dataW hfix hm (L:=J₀*E) (fun u => (rep u).1)
    hχ hζ ?_ ?_ hx₀
  · intro σ u j
    exact ((rep u).2 σ j).trans (le_of_eq (congrArg (fun t : ℝ => (2:ℝ)^t) heq))
  · exact (run ⟨fun _ => 0,by simp⟩ 1 σ₀).1.trans hle

#print axioms manyPairAtlasJoint
end
end Q484.CompareFull

