import Q484.SignedDirection.UnifiedGuardWeightedSlots
import Q484.SignedDirection.UnifiedGuardActualBudget
namespace Q484.HeightGrid
open Q484.Katz
open Q484.Height Q484.CompareFull Q484.Corners Q484.Compression Q484.General Q484.TraceNext
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Q484.JointCrystal Q484.CrystalFull
open Q484.Scales Q484.Upper Filter
set_option backward.isDefEq.respectTransparency true

open Q484.HeightDisk

open Q484.HeightFull Q484.QuantTheta Q484.ChartPhysical Q484.FourierCut
open MarkedProjection ComplexFactor
local instance guardWeightedBudgetAdd {d N : ℕ} : AddCommGroup (Multiplicative (Fin d → ZMod N)) :=
  inferInstanceAs (AddCommGroup (Fin d → ZMod N))
theorem unifiedGuardWeightedBudget {seq degSeq : ℕ → ℕ} (scale : PaperScale seq degSeq)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    (L : ℕ) (α Cstar rstar δ power : ℝ) (hα : 0 < α) (hCs : 0 ≤ Cstar)
    (hrs : Cstar+5 ≤ rstar) (hps : rstar+1 ≤ power) (hds : δ ≤ power) :
    ∀ᶠ i in atTop,
    let m₀ := seq i
    let N := m₀ ^ k
    let β := Fin ⌈X m₀^3⌉₊
    let R := smoothR m₀
    let J := wideJet k m₀
    let J₁ := jetOrder m₀
    let full := collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)
    let archR := (m₀:ℝ)*R^44
    let I := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] [Nonempty β] {F : Type} [Field F] [NumberField F]
      {ι₀ K₀ : Type} [Fintype ι₀] {JJ : ι₀ → Type} [∀ i, Fintype (JJ i)]
      [Field K₀] [Algebra K₀ F] (τ : F →+* ℂ) (ζ : F) (imag : K₀)
      (V : Fin d → Unit × P JJ → MvPolynomial (Unit × P JJ) K₀)
      (M : Matrix (Fin d) (Fin d) ℂ) (point : I → Unit → P JJ → F)
      (w c : ℕ) (T C₁ pack C₀ : ℝ) (r₀ : Fin k × β),
      WideDyadicOutput (m:=m₀) τ ζ imag V (fun _ : Fin k => M) point w c T C₁ pack C₀ →
    ∃ (Q : BoundedFrequency d m₀ → MvPolynomial (Unit × P JJ) K₀)
      (degQ bitsQ : ℕ) (H : ℝ) (deleted : ℕ),
    deleted = hpDeleted d (m₀^k) (wideJet k m₀) (smoothR m₀) ∧
    0 ≤ H ∧ (∀ u, (Q u).totalDegree ≤ degQ) ∧
    (∀ u j, ∃ a b : ℤ, (2:K₀)^bitsQ * (Q u).coeff j = (a:K₀) + (b:K₀)*imag) ∧
    (∀ (ψ : K₀ →+* ℂ) u j, ‖ψ ((Q u).coeff j)‖ ≤ Real.exp H) ∧
    (degQ:ℝ) ≤ (m₀:ℝ)*smoothR m₀^w ∧ H + bitsQ * Real.log 2 ≤ (m₀:ℝ)*smoothR m₀^w ∧
    (deleted:ℝ) + (Fintype.card (JetIndex d (wideJet k m₀) × I):ℝ) * (2 * ((c+2:ℕ):ℝ)) / (smoothR m₀)^31 ≤
      C₁*((smoothR m₀)^30)⁻¹*Fintype.card (JetIndex d J × I) ∧
    (let a := fun u (x : I) j => entry77Expand (mixedJetPoly V Q u j).support
      (fun t => algebraMap K₀ F ((mixedJetPoly V Q u j).coeff t))
      (guardWord (MarkedProjection.denom JJ)) (guardPure (MarkedProjection.denom JJ) (point x))
    ∀ (χ : I → I →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
    ∀ (r : (Fin k × β)) (u : BoundedFrequency d m₀),
      ∃ L E : Matrix (JetIndex d (wideJet k m₀) × I) (JetIndex d (wideJet k m₀) × I) ℂ, (productJet (wideJet k m₀) (a u)).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun _ => M) (wideJet k m₀) r u + L + E ∧
        L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m₀:ℝ)*(smoothR m₀)^T))) ∧
    ∀
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)))]
    (fw : complexBallApproximation F)
    (hr : 2 ≤ R) (costU recv arch : ℝ)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)] [Fintype (BoundedFrequency d m₀)]
    (row col : J₀ → I₀),
    let Atom := Unit × P JJ

    let support := fun u j => (mixedJetPoly V Q u j).support
    let coeff := fun u j => guardScaleCoeff q (MarkedProjection.guardWeight JJ) (fun t => algebraMap K₀ F ((mixedJetPoly V Q u j).coeff t)) (guardWord (MarkedProjection.denom JJ))
    let words := fun (_ : BoundedFrequency d m₀) (_ : Fin d → ℕ) => guardWord (MarkedProjection.denom JJ)
    let pure := fun x k => (q:F)^MarkedProjection.guardWeight JJ k * guardPure (MarkedProjection.denom JJ) (point x) k
    ∀
    (approx : I → Atom → MvPolynomial (MarkParam I₀ J₀) F)
    (polyCost polyRecv polyArch : ℝ)
    (hv : 0 ≤ recvHeight) (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M) (h44 : archR ≤ M)
    (hsize : recv ≤ M) (hbc : recvHeight + R^192 ≤ M)
    (cutoff : ℕ) (D E : Ideal (𝓞 F)) (r d₀ : ℕ)
    (n : ℕ) (hn : 0 < n) (hnD : (n : 𝓞 F) ∈ D * E^r)
    (hc : ∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, IdealClears D (coeff u k t))
    (hp : ∀ y w, gridIdealClear E (approx y w))
    (hl : ∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, (words u k t).length ≤ r)
    (hd : r * d₀ ≤ cutoff + J)
    (Mass Cap g : ℝ) (hm : 1 ≤ Mass) (hh : 0 ≤ Cap) (hg : 0 ≤ g)
    (ha : ∀ (τ : F →ₐ[ℚ] ℂ) y w, (approx y w).totalDegree ≤ d₀ ∧ nodeMass τ 1 (approx y w) ≤ Mass)
    (ht : ∀ (τ : F →ₐ[ℚ] ℂ) u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, ‖τ (coeff u k t)‖ ≤ Cap)
    (hmass : ∀ u k, (∑ j, k j) ≤ J → ((support u k).card : ℝ) * (Cap * Mass^r) ≤ Real.exp g)
    (sample : Finset I) (p Bp : ℕ)
    (hs : sample.Nonempty) (hs' : p^2 ≤ sample.card) (hR : R^31 ≤ (p:ℝ))
    (height polyHeight : ℝ) (hheight : 0 ≤ height) (hvP : 0 ≤ polyHeight)
    (hnum : (n:ℝ) ≤ (2:ℝ)^polyHeight)
    (hcostP : normalizedLogNorm (D * E^r) + g ≤ height)
    (hBp : ballThreshold F + sample.card * height ≤ Bp * Real.log 2)
    (hcst : (Bp + (height / Real.log 2 + polyHeight)) * Real.log 2 ≤ polyCost)
    (hrecvP : (Bp : ℝ) ≤ polyRecv) (hrP : polyHeight ≤ polyRecv)
    (harchP : g / Real.log 2 ≤ polyArch)
    (B : ℕ) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (H : ℝ) (b : FinitePlace F → ℝ)
    (aa : InfinitePlace F → ℝ) (A Hbudget rawHeight aMax : ℝ),


    (∀ l (x : I), (sample.filter fun y => x+y ∈ bad l).card ≤ c) →
    (∀ l (x : I), (sample.filter fun y => x+y ∈ bad' l).card ≤ c) →
    0 ≤ H → ballThreshold F + sample.card * H ≤ B * Real.log 2 →
    (∀ i, ∃ (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧
      (∀ v : FinitePlace F, jinPureBounds support coeff words (pure i) J v (Real.exp (f v)) false) ∧
      (∀ v : InfinitePlace F, jinPureBounds support coeff words (pure i) J (fun z => ‖v.embedding z‖) (Real.exp (a v)) true) ∧
      ∀ s, coefficientCost s f a ≤ H) →
    (∀ (v : FinitePlace F) i, i ∉ bad v → jinPureBounds support coeff words (pure i) J v ((2:ℝ)^b v) false) →
    (∀ (v : InfinitePlace F) i, i ∉ bad' v → jinPureBounds support coeff words (pure i) J (fun z => ‖v.embedding z‖) ((2:ℝ)^aa v) true) →

    0 ≤ A → 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A →
    (∀ w, 0 ≤ b w) → (∀ w, 0 ≤ aa w) →
    (∀ s, coefficientCost s b aa ≤ Hbudget) →
    (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q rawHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) →
    (∀ v, aa v ≤ aMax) →
    (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ costU →
    max ((2 : ℝ)^B) ((2 : ℝ)^rawHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv →
    (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch →
    let a := fun u y k => entry77Expand (support u k) (coeff u k) (words u k) (pure y)
    let W := ↥(primesOverFinset place (𝓞 F))
    let Y := JetIndex d J × I
    let K := receiveField F q place
    let σ := fun v : W => algebraMap F (K v)
    let raw := fun u => productJet J (a u)
    ∀ {A : Type} [Field A] [CharZero A] (incl : ∀ v : W, A →+* K v) (z : MarkParam I₀ J₀ → A) (shift : W → Equiv.Perm I)
      (except : W → (BoundedFrequency d m₀) → Finset I),
    ∀ {ι κ : Type} (ix : Fin d ≃ Q484.Crystal.Col ι κ)
    [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → A) (B₀ : Matrix (Fin 2) (Fin 2) A)
    (c₁ c₂ : Cross ι κ A) {width : ℕ} (y₀ : Node ι κ width)
    (hb : B₀.det = 1)
    (hrd : k = 2 * degreeBound p),
    let slots := jinDirectionSlot (ι:=ι) (κ:=κ) I₀ J₀
    let znew := jinSlots z (jinDirectionPoint p mp B₀ c₁ c₂ y₀)
    let poly := fun u y k => entry77Expand (support u k) (C ∘ coeff u k) (words u k)
      (fun a => rename (jinOldSlot ι κ) (approx y a))
    let x := fun v => incl v ∘ z
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) →
    ∀ (cut : ℕ), 1 ≤ P → recvHeight ≤ P → 21*P ≤ (cut:ℝ) →
    (∀ v u k, (∑ i, k i) ≤ J → ∀ t ∈ support u k, ‖σ v (coeff u k t)‖ ≤ (2:ℝ)^recvHeight) →
    (∀ v u y, y ∉ except v u → ∀ w, localPair 1 ((((q:ℝ)^2)⁻¹)^(cut+1)) (σ v (pure y w)) (eval (x v) (MvPolynomial.map (σ v) (approx (shift v y) w)))) →
    let D := cutoff + J
    let archT := (2:ℝ)^polyArch
    let costT := 2 * polyCost
    ∃ T : Matrix Y Y F, ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * ((0:ℕ):ℝ)) ∧
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q
    ∃ U : Matrix Y Y F, ∃ lift : W → (BoundedFrequency d m₀) → Matrix Y Y F,
    let repl : W → (BoundedFrequency d m₀) → Matrix Y Y (MvPolynomial (MarkParam (I₀ ⊕ Option (Col ι κ)) J₀) F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial (MarkParam (I₀ ⊕ Option (Col ι κ)) J₀) F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (c:ℝ) + 2 * ((0:ℕ):ℝ))) ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU ∧
    ∃ E : Ideal (𝓞 F), ∀
    (labels : (↥(allSelections (Fin (k)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype labels)] [DecidableEq (Subtype labels)]
    (χ : (Fin (k) × β) → I → I →* Fˣ) (ζ : F) (phase : (Fin (k) × β) → I → Fin d → ZMod N)
    ,
    let dataW := jinDirectionData ix slots k F
    let receiving := receivingJet p mp B₀ c₁ c₂ y₀ = pureCoordinates (2 * degreeBound p) (jetDirection ι κ A)
    ∀
    (Z : SingleAlphabet (Fin (k) × β) d m₀ → Matrix (Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (k) × β → I)) × (Fin (k) × β → JetIndex d J))) (Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (k) × β → I)) × (Fin (k) × β → JetIndex d J))) F)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m₀ J₁) (Subtype labels) (fun _ u => raw u * U)
      (jetRight χ phase full J₁ J (movingDirection β
        (fun v => pureCoordinates (k) (Q484.JointCrystal.jetDirection ι κ F ∘ ix) v)) ζ labels m₀) l)

    (hphase : ∀ s, Function.Bijective (phase s))
    (hroot : ζ ^ N = 1) (hχ : ∀ s, Function.Injective (χ s)),
    let small := Real.log ((Fintype.card (Fin k × β → I) * (J₁ + full.card * (m₀-1)).factorial : ℕ) : ℝ) / Real.log 2
    (∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ costU +
        Real.log ((Fintype.card (Fin k × β → I) * (J₁ + full.card * (m₀-1)).factorial : ℕ) : ℝ) ∧
      (∀ s i j, IdealClears D (Z s i j)) ∧
      ∀ s (τ : F →+* ℂ) i j, ‖τ (Z s i j)‖ ≤ (2:ℝ)^(max (max arch archR) 0)) ∧
    let cost := costU + costT + costLift
    let B := (Fintype.card Y:ℝ) * (((D:ℝ)+1)^Fintype.card (MarkParam (I₀ ⊕ Option (Col ι κ)) J₀) * (archT + archLift))
    let T := J₁ + full.card * (m₀-1)
    let n := Fintype.card (Fin (k) × β → I) * (dataW.denominator)^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 F)}
    let letters := fun w => modelReplacement labels full m₀ J₁ J (fun _ => repl w)
      dataW.coeff χ ζ phase
    let deg := max D ((J₁ + full.card*(m₀-1))*dataW.degree)
    let b : ℝ := max 1 (dataW.mass * ((deg+1:ℕ):ℝ)^dataW.degree)
    let right := (1 + Fintype.card ↥(allSelections (Fin (k)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (k)) (β × Fin d))ᶜ) ⊕ (Fin (k) → β)) : ℝ) *
          b * (1 + J : ℝ)^Fintype.card (Fin (k) × β)) ^ (J₁ + full.card * (m₀-1))
    let Y := Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (k) × β → I)) × (Fin (k) × β → JetIndex d J))
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log (dataW.denominator : ℝ)) ∧
    (∀ w l i j, (letters w l i j).totalDegree ≤ deg) ∧
    (∀ w l i j, gridIdealClear den (letters w l i j)) ∧
    (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam (I₀ ⊕ Option (Col ι κ)) J₀) deg * max (B * ((deg+1:ℕ):ℝ)^D) right)) ∧
    (∀ w l i j, ‖σ w (Z l i j)‖ ≤ (2:ℝ)^M) ∧
    ((receiving → ∀ w l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ w (Z l i j))
      (eval (incl w ∘ znew) (MvPolynomial.map (σ w) (letters w l i j)))) 
    ) ∧ let mass₀ := (Fintype.card Y:ℝ) * (gridMassFactor (MarkParam (I₀ ⊕ Option (Col ι κ)) J₀) deg * max (B * ((deg+1:ℕ):ℝ)^D) right)
      let A₁ := Fintype.card ↥(allSelections (Fin k) (β × Fin d))
      let A₂ := Fintype.card (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))
      let U := auxU k m₀
      let pp := k*(3*2^k)
      let tol := (2:ℝ)^(-3*P*R^power)
      ∀ (c₀ u₀ : ℝ), P = precision α m₀ (degSeq i) →
      0 ≤ u₀ → c₀+u₀+u₀+2 ≤ Cstar →
      Real.logb 2 (max 1 (Fintype.card Y:ℝ)) ≤ P*R^c₀ →
      (deg:ℝ)+2 ≤ P*R^c₀ → (T:ℝ) ≤ P*R^c₀ →
      Real.logb 2 (max 1 B) ≤ P*R^c₀ →
      1 + Real.logb 2 (max 1 (A₁:ℝ)) + Real.logb 2 (max 1 (A₂:ℝ)) +
        (Real.logb 2 (max 1 dataW.mass) + Real.logb 2 ((deg:ℝ)+1)*dataW.degree) +
        Real.logb 2 (1+(J:ℝ))*Fintype.card (Fin k × β) ≤ R^u₀ →
      Real.logb 2 ((deg:ℝ)+1) ≤ R^u₀ → (Fintype.card (MarkParam (I₀ ⊕ Option (Col ι κ)) J₀):ℝ) ≤ R^u₀ →
      ∀ {size bits bits₀ : ℕ} {B₁ b₁ : ℝ},
      Fintype.card Y ≤ 2^(U/2) → size ≤ m₀^L → bits ≤ U → (bits₀:ℝ) ≤ (m₀:ℝ)*R^rstar →
      B₁ ≤ (2:ℝ)^(P*R^Cstar) → b₁ ≤ (2:ℝ)^(P*R^Cstar) →
      ∃ t : ℕ, 3 ≤ t ∧ bits₀ ≤ t ∧ (t:ℝ) ≤ P*R^rstar ∧
        (1+(Fintype.card Y:ℝ)*(max 1 mass₀)^k)^pp * (max 1 (size:ℝ))^(pp*(k*deg)) ≤ 2^t ∧
        B₁ ≤ 2^t ∧ b₁ + (tol+tol) ≤ 2^t ∧
        tol+tol ≤ (2:ℝ)^(-(P/2*R^δ) -
          (((t:ℝ)+((t*4:ℕ):ℝ))*((bits:ℝ)+1)+bits+t+2+(pp:ℝ)+((t:ℝ)+t)*(pp:ℝ))) := by
  filter_upwards [entry75JinAtomicSlots scale hk hdim,
    Q484.SingleCrystal.unifiedGuardActualBudget scale (k:=k) (by omega) L α Cstar rstar δ power hα hCs hrs hps hds] with i sizes budget
  intro m₀ N β R J J₁ full archR I _ _ F _ _ ι₀ K₀ _ JJ _ _ _ τ ζ imag V M point w c T C₁ pack C₀ r₀ hw
  obtain ⟨Q,degQ,bitsQ,H₀,del,hd₁,hh₁,hdeg,hbits,hψ,hdegQ,hcostQ,hdel,hleft⟩ :=
    unifiedGuardActual τ ζ imag V M point w c T C₁ pack C₀ r₀ hw
  refine ⟨Q,degQ,bitsQ,H₀,del,hd₁,hh₁,hdeg,hbits,hψ,hdegQ,hcostQ,hdel,hleft,?_⟩
  intro Base _ _ _ q _ place _ _ recvHeight _ fw hr costU recv arch
  intro I₀ J₀ _ _ _ _ _ _ _ _ row col Atom support coeff words pure approx polyCost polyRecv polyArch hv P M hP hM h44 hsize hbc
  intro cutoff D E r d₀ n hn hnD hc hp hl hd Mass Cap g hm hh hg ha ht hmass sample p Bp hs hs' hR
  intro height polyHeight hheight hvP hnum hcostP hBp hcst hrecvP hrP harchP B bad bad' H b aa A Hbudget rawHeight aMax
  intro hf hi hH hB env fin inf hA hcount hb ha₀ hcost hrecv hmax hcu hrec har
  intro a W Y K σ raw A₁ _ _ incl z shift except ι κ ix _ _ p₁ mp B₀ c₁ c₂ width y₀ hdet hrd slots znew poly x op mask e m deleted hbad cut hp₁ hr₁ hcut hc₀ atom
  letI : Nonempty (JetIndex d (seq i * ⌈smoothR (seq i)⌉₊ ^ (k+65))) := ‹Nonempty (JetIndex d J)›
  obtain ⟨T₁,hT,U,lift,hU,hlift,hraw,hjoint,E₁,rest⟩ := sizes q place recvHeight fw hr c costU recv arch row col
    support coeff words pure approx polyCost polyRecv polyArch hv P M hP hM h44 hsize hbc
    cutoff D E r d₀ n hn hnD hc hp hl hd Mass Cap g hm hh hg ha ht hmass sample p Bp hs hs' hR
    height polyHeight hheight hvP hnum hcostP hBp hcst hrecvP hrP harchP B bad bad' H b aa A Hbudget rawHeight aMax
    hf hi hH hB env fin inf hA hcount hb ha₀ hcost hrecv hmax hcu hrec har
    incl z shift except ix p₁ mp B₀ c₁ c₂ y₀ hdet hrd deleted hbad
    ((((q:ℝ)^2)⁻¹)^(cut+1)) (by positivity) (entry75JinCutBound q hp₁ hr₁ cut hcut) hc₀ atom

  refine ⟨T₁,hT,U,lift,hU,hlift,hraw,hjoint,E₁,?_⟩
  intro labels _ _ χ ζ phase dataW receiving Z hZ hphase hroot hχ small
  obtain ⟨hz,hden,hnorm,hdeg,hclr,hmass,hlocal,hpair⟩ := rest labels χ ζ phase Z hZ hphase hroot hχ
  refine ⟨hz,hden,hnorm,hdeg,hclr,hmass,hlocal,hpair,?_⟩
  intro mass₀ A₁ A₂ U₁ pp tol c₀ u₀ heq hu hcA hy hdeg₁ ht₁ hbl hright hlog hv₁
  intro size bits bits₀ B₁ b₁ hdim₁ hsize₁ hbits hbits₀ hbj hb₂
  subst P
  exact budget (MarkParam (I₀ ⊕ Option (Col ι κ)) J₀) _ _ _ dataW.degree A₁ A₂ J
    (Fintype.card (Fin k × β)) _ dataW.mass c₀ u₀ hu hcA (by positivity) hy hdeg₁ ht₁ hbl
    hright hlog hv₁ hdim₁ hsize₁ hbits hbits₀ hbj hb₂
#print axioms unifiedGuardWeightedBudget
end Q484.HeightGrid




