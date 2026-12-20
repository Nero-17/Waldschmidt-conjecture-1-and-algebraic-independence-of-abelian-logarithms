import Q484.SingleCrystal.ManyPairAtlasLiftIf
import Q484.SingleCrystal.ManyPairCanonicalFamily
import Q484.SingleCrystal.ManyPairConditionalReceive
import Q484.SingleCrystal.StreamDirectionCanonicalFixed
namespace Q484.CompareFull
open Q484.Tensor Q484.Readout
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {r d : ℕ} {I J : Type}
open Q484.Local Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed NumberField IsDedekindDomain
open scoped NumberField
open Q484.JointCrystal Q484.CrystalFull

theorem manyPairAtlasUniform (r : ℕ) [Finite I] [Fintype J] [DecidableEq J]
    {ι : Type} [Fintype ι] [DecidableEq ι] (e : Fin d ≃ Letter ι)
    (lift : ι × Fin 5 ↪ MarkParam I J)
    (f : MvPolynomial (Empty ⊕ Slots ι) ℚ)
    {E : Type} [Field E] [CharZero E] (B₀ : ι → Q484.CrystalFull.Frame E) (hb : ∀ j, (B₀ j).det = 1)
    (anchor : ι → Fin 5 → ℕ) (ha : manyAnchorValue f anchor ≠ 0) :
    ∃ (bound den deg : ℕ) (mass : ℝ) (z : MarkParam I J → E),
      0 < den ∧ (∀ i j, anchor i j ≤ bound) ∧
      (∀ i, fiveShears (fun j => z (lift (i,j))) = B₀ i) ∧
      ∀ {D : ℕ} (a : ManyNode ι D), manyNodeNat a = anchor →
      ∀ (K : Type) [Field K] [NumberField K],
      let dataW := streamDirectionGrid e lift r f a K
      let receiving := manyReceivingJet r B₀ a (aeval (manyEntries Empty.elim B₀) f) (manyGridValueOver E f a) =
        pureCoordinates (2*r) (manyDirection ι E)
      dataW.denominator = den ∧ dataW.degree = deg ∧ dataW.mass = mass ∧
    ∀ {N : ℕ} [NeZero N] {β G : Type} [Fintype β] [DecidableEq β]
    [Group G] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (m₀ J₁ J₀ : ℕ)
    (χ : (Fin (2*r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (2*r) × β) → G → Fin d → ZMod N)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base K]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation K)
    (R : ℝ) (hr : 0 < R)
    (jets : (BoundedFrequency d m₀) → G → (Fin d → ℕ) → K)
     [Nonempty (JetIndex d J₀)] [Fintype (BoundedFrequency d m₀)]
    (poly : ↥(primesOverFinset place (𝓞 K)) → (BoundedFrequency d m₀) → G → (Fin d → ℕ) → MvPolynomial (MarkParam I J) K)
    (hv : 0 ≤ recvHeight)
    (prec M : ℝ) (hP : 0 ≤ prec) (hM : 0 ≤ M),
    let W := ↥(primesOverFinset place (𝓞 K))
    let Y := JetIndex d J₀ × G
    let Recv := receiveField K prime place
    let σ := fun v : W => algebraMap K (Recv v)
    let raw := fun u => productJet J₀ (jets u)
    ∀ (incl : ∀ v : W, E →+* Recv v) (shift : W → Equiv.Perm G)
      (except : W → (BoundedFrequency d m₀) → Finset G),
    let op := fun v u => waveShear (productPerm d J₀ (shift v)) (productJet J₀ (poly v u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let exp₀ := ⌈M / (Real.log prime / Real.log 2)⌉₊
    let exp₁ := 2 * exp₀ + ⌈40 * prec / (Real.log prime / Real.log 2)⌉₊ + 1
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted) →
    (receiving → ∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ →
      localPair ((2:ℝ)^recvHeight) ((2:ℝ)^(-40*prec)) (σ v (jets u y j))
        (eval (incl v ∘ z) (MvPolynomial.map (σ v) (poly v u (shift v y) j)))) →
    (∀ v u i j, ‖σ v ((raw u) i j)‖ ≤ (2:ℝ)^M) →
    ∀ T : Matrix Y Y K, ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(0:ℝ)) →
    recvHeight ≤ M →
    (∀ s, Function.Injective (χ s)) → ζ ^ N = 1 →
    ((Fintype.card (Fin (2*r) × β → G) * (J₁ + full.card * (m₀-1)).factorial : ℕ) : ℝ) ≤ (2:ℝ)^M →
    let corr := fun v => waveShear (productPerm d J₀ (shift v)) T
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold K) * (prime:ℝ)^exp₁ / (prime:ℝ)^exp₀)^2
    let costLift := 2 * (exp₀:ℝ) * Real.log prime + Real.log (max 1 archLift)
    ∃ adj : W → (BoundedFrequency d m₀) → Matrix Y Y K,
    let repl : W → (BoundedFrequency d m₀) → Matrix Y Y (MvPolynomial (MarkParam I J) K) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : K →+* MvPolynomial (MarkParam I J) K) + (adj v u).map C
    (∀ v u i j, ∃ t : 𝓞 K, ((prime^(2*exp₀):ℕ):K) * adj v u i j = algebraMap (𝓞 K) K t) ∧
    (∀ v u i j (τ : K →+* ℂ), ‖τ (adj v u i j)‖ ≤ archLift) ∧
    (receiving → jointEnvelope (K := K) (fun t => ∃ v u i j, adj v u i j = t) costLift) ∧
    (∀ v u, ((adj v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (0:ℝ) + 2 * (0:ℝ))) ∧
    let rawL := singleLetters (RetainedBox full m₀ J₁) (Subtype P) (fun _ => raw)
      (jetRight χ q full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (2*r) (Q484.JointCrystal.manyDirection ι K ∘ e) v)) ζ P m₀)
    (∀ v l i j, ‖σ v (rawL l i j)‖ ≤ (2:ℝ)^M) ∧
    (receiving → ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*prec)) (σ v (rawL l i j))
      (eval (incl v ∘ z) (MvPolynomial.map (σ v) (modelReplacement P full m₀ J₁ J₀ (fun _ => repl v)
        dataW.coeff χ ζ q l i j)))) := by
  obtain ⟨bound,den,deg,mass,z,hd,hs,hz,_,params⟩ :=
    streamDirectionCanonicalFixed e lift r f B₀ hb anchor ha 0
  refine ⟨bound,den,deg,mass,z,hd,hs,hz,?_⟩
  intro D a hy K _ _ dataW receiving
  obtain ⟨_,hden,hdeg,hmass,hw⟩ := (params a hy).2 K
  refine ⟨hden,hdeg,hmass,?_⟩
  intro N _ β G _ _ _ _ _ _ P _ _ full m₀ J₁ J₀ χ ζ q
  intro Base _ _ _ prime _ place _ _ recvHeight fw R hr jets _ _ poly hv prec M hP hM
  intro W Y Recv σ raw incl shift except op mask exp₀ exp₁ deleted hbad hp hl T ht hm hχ hζ hsize
  intro corr archLift costLift
  obtain ⟨adj,hd',ha',he',hr',hpair⟩ :=
    manyPairAtlasLiftIf (J:=J₀) prime place recvHeight fw receiving R hr jets poly hv prec M hP hM
      (fun v => incl v ∘ z) shift except deleted hbad hp hl T ht hm
  refine ⟨adj,?_⟩
  intro repl
  refine ⟨hd',ha',he',hr',?_⟩
  intro rawL
  have run := fun v : W => manyPairConditionalReceive P full m₀ J₁ J₀
    (fun _ => repl v) χ ζ q e (fun _ => raw) prime (σ v) (incl v) z dataW receiving
    (fun hr => hw hr (σ v) (incl v))
    (B:=(2:ℝ)^M) (ε:=(2:ℝ)^(-40*prec)) (by positivity) (by positivity)
    (fun _ => hl v) (fun hr _ => hpair hr v) hχ hζ hsize
  exact ⟨fun v => (run v).1,fun hr v => (run v).2 hr⟩
#print axioms manyPairAtlasUniform
end
end Q484.CompareFull
