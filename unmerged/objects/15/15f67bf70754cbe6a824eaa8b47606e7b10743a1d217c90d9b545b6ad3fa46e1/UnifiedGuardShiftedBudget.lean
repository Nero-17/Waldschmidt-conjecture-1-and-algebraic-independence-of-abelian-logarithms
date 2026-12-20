import Q484.SignedDirection.UnifiedGuardActualBudget
import Q484.JointCrystal.Entry75JinShiftedPlaces
import Q484.JointCrystal.Entry75JinAtomicSlots
import Q484.JointCrystal.Entry75JinMarkedCut
import Q484.JointCrystal.Entry75JinCutPhase
import Q484.Division.ReceivePadic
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

open Q484.HeightFull Q484.Signed.Direct
local instance shiftedBudgetAdd {d N : ℕ} : AddCommGroup (Multiplicative (Fin d → ZMod N)) :=
  inferInstanceAs (AddCommGroup (Fin d → ZMod N))
theorem unifiedGuardShiftedBudget {seq degSeq : ℕ → ℕ} (scale : PaperScale seq degSeq)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) {B₀ : Type} [LinearOrder B₀] [Fintype B₀] (idx : Fin d ≃ Col B₀ (PairIndex B₀))
    (L : ℕ) (α Cstar rstar δ power : ℝ) (hα : 0 < α) (hCs : 0 ≤ Cstar)
    (hrs : Cstar+5 ≤ rstar) (hps : rstar+1 ≤ power) (hds : δ ≤ power) :
    ∀ᶠ i in atTop,
    let m₀ := seq i
    let N := m₀ ^ k
    let β := Fin ⌈X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let J₁ := jetOrder m₀
    let full := collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)
    let archR := (m₀:ℝ)*R^44
    let I := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] [Nonempty β] {F : Type} [NormedField F] [NumberField F] [DecidableEq F]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)))]
    (fw : complexBallApproximation F)
    (hr : 2 ≤ R) (c : ℕ) (costU recv arch : ℝ)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)] [Fintype (BoundedFrequency d m₀)]
    (row col : J₀ → I₀)
    (Ds : Bool → WeierstrassCurve.Affine F) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
    (φs : ∀ b, Bs b ≃+ (Ds b).Point) (Q poles : B₀ → Bs true)
    (slope : (Ds true).Point → F) (g₂ : F) (ix₀ : B₀ → MarkParam I₀ J₀) (cut : ℕ)
    {Term : Type}
    (support : BoundedFrequency d m₀ → (Fin d → ℕ) → Finset Term)
    (coeff : BoundedFrequency d m₀ → (Fin d → ℕ) → Term → F)
    (words : BoundedFrequency d m₀ → (Fin d → ℕ) → Term → List (CurveBoxBlock B₀)),
    let pure := entry75JinAtomicPure Ds Bs labs φs idx q Q
    let approx := entry75JinAtomicApprox Ds Bs labs φs idx q slope g₂ ix₀ cut
    ∀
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
    ∀ {A : Type} [Field A] [CharZero A] (incl : ∀ v : W, A →+* K v) (z : MarkParam I₀ J₀ → A) (compatible : W → (B₀ → ZMod N × ZMod N) → Prop)
    (hp₁ : 1 ≤ P) (hr₁ : recvHeight ≤ P) (hcut : 21*P ≤ (cut:ℝ))
    (hc₀ : ∀ v u k, (∑ i, k i) ≤ J → ∀ t ∈ support u k, ‖σ v (coeff u k t)‖ ≤ (2:ℝ)^recvHeight)
    (kept : ∀ v, ∃ r, compatible v r ∧
      ∀ (c : PairIndex B₀ → ZMod N) (b : (B₀ → ZMod N × ZMod N) → PairIndex B₀ → ZMod N)
        (y : I),
      let w := rankArchShift idx r c (fun _ a _ => b a) y
      curveBoxPointKeep idx (labs false) (labs true) Q poles y.toAdd →
      curveBoxPointKeep idx (labs false) (labs true) 0 0 w.toAdd →
      ∀ j, localPair 1 ((((q:ℝ)^2)⁻¹)^(cut+1)) (σ v (pure y j))
        (eval (incl v ∘ z) (MvPolynomial.map (σ v) (approx w j)))),
    ∃ r₀ : W → B₀ → ZMod N × ZMod N, (∀ v, compatible v (r₀ v)) ∧
    ∀ (c₀ : W → PairIndex B₀ → ZMod N)
      (b₀ : W → (B₀ → ZMod N × ZMod N) → PairIndex B₀ → ZMod N),
    let shift := fun v => rankArchShift idx (r₀ v) (c₀ v) (fun _ a _ => b₀ v a)
    let deleted := Fintype.card (JetIndex d J) * (Fintype.card I / ⌊R⌋₊^40)
    (deleted:ℝ)*R^31 ≤ Fintype.card Y ∧
    ∃ except : W → BoundedFrequency d m₀ → Finset I,
    (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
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
  filter_upwards [entry75JinAtomicSlots scale hk hdim,scale.m_top.eventually (entry75JinShiftedPlaces idx),
    Q484.SingleCrystal.unifiedGuardActualBudget scale (k:=k) (by omega) L α Cstar rstar δ power hα hCs hrs hps hds] with i sizes dropRows budget
  intro m₀ N β R J J₁ full archR I _ _ F _ _ _ Base _ _ _ q _ place _ _ recvHeight _ fw hr c costU recv arch
  intro I₀ J₀ _ _ _ _ _ _ _ _ row col Ds Bs _ labs φs Q poles slope g₂ ix₀ cut Term support coeff words pure approx polyCost polyRecv polyArch hv P M hP hM h44 hsize hbc
  intro cutoff D E r d₀ n hn hnD hc hp hl hd Mass Cap g hm hh hg ha ht hmass sample p Bp hs hs' hR
  intro height polyHeight hheight hvP hnum hcostP hBp hcst hrecvP hrP harchP B bad bad' H b aa A Hbudget rawHeight aMax
  intro hf hi hH hB env fin inf hA hcount hb ha₀ hcost hrecv hmax hcu hrec har
  intro a W Y K σ raw A₁ _ _ incl z compatible hp₁ hr₁ hcut hc₀ kept
  obtain ⟨r₀,hcom,rows⟩ := dropRows k (by omega) (U:=BoundedFrequency d m₀)
    Ds Bs labs φs q Q poles slope g₂ ix₀ cut σ (fun v => incl v ∘ z) compatible kept
  refine ⟨r₀,hcom,?_⟩
  intro c₀ b₀ shift deleted
  obtain ⟨except,pairs,hsize'⟩ := rows c₀ b₀
  obtain ⟨hbad,hcard⟩ := hsize' J
  refine ⟨hcard,except,hbad,?_⟩
  intro ι κ ix _ _ p₁ mp B₁ c₁ c₂ width y₀ hdet hrd
  obtain ⟨T₁,hT,U,lift,hU,hlift,hraw,hjoint,E₁,rest⟩ := sizes q place recvHeight fw hr c costU recv arch row col
    support coeff words pure approx polyCost polyRecv polyArch hv P M hP hM h44 hsize hbc
    cutoff D E r d₀ n hn hnD hc hp hl hd Mass Cap g hm hh hg ha ht hmass sample p Bp hs hs' hR
    height polyHeight hheight hvP hnum hcostP hBp hcst hrecvP hrP harchP B bad bad' H b aa A Hbudget rawHeight aMax
    hf hi hH hB env fin inf hA hcount hb ha₀ hcost hrecv hmax hcu hrec har
    incl z shift except ix p₁ mp B₁ c₁ c₂ y₀ hdet hrd deleted hbad
    ((((q:ℝ)^2)⁻¹)^(cut+1)) (by positivity) (entry75JinCutBound q hp₁ hr₁ cut hcut) hc₀
    pairs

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
#print axioms unifiedGuardShiftedBudget
end Q484.HeightGrid


