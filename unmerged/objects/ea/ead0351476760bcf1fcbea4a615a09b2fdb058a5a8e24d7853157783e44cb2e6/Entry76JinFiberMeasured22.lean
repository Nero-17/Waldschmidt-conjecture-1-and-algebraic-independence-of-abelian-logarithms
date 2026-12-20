import Q484.Katz.Entry76JinFiberBudgetCorrected22
import Q484.JointCrystal.Entry75JinSplitMeasured
import Q484.Katz.Entry76JinFiberNumCorrected22
import Q484.JointCrystal.ManyDyadicBits
import Q484.Katz.Entry75FiberActualCorrected22
import Q484.Katz.Entry76JinGuardNum
open Q484.Katz Q484.MovingCompare
open Real (exp log)
namespace Q484.NodeVary
open Q484.Upper Q484.JointCrystal
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales Q484.Criterion Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open NumberField MvPolynomial
open Q484.General Q484.Local
open Q484.SingleCrystal Q484.CompareFull Q484.Corners Q484.TraceNext Q484.HeightGrid
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
open Q484.SingleCrystal Q484.CompareFull Q484.Mixed Q484.Local
open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
open Q484.CrystalFull Q484.General Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true


open Q484.Spectral Q484.Division
set_option maxHeartbeats 1200000
set_option Elab.async false
open IsDedekindDomain
set_option maxHeartbeats 9000000
theorem entry76JinFiberMeasured22 {j d : ℕ} (hj : 2 ≤ j) (hd : 0 < d)
    {I : Type} [Fintype I] [DecidableEq I] (equ : Fin d ≃ I)
    (C' z' : ℝ) (hz : 2*((j:ℝ)+65) ≤ z') (E : ℕ)
    {Γ : Type} (planar : PlanarInput Γ)
    {F : ℕ → Set ((Fin j → I) → ℤ)} {pool : ℕ → Finset ℕ} [∀ i, ∀ l : ↥(pool i), Fact l.val.Prime]
    {q deg : ℕ → ℕ} (scale : PaperScale (fun i => sampledIndex (F i) (pool i) (q i)) deg)
    {word : (Fin j → I)} {w : (Fin j → I) → ℂ} {p : ℕ} {n : ℕ → ℕ}
    {power cost α C₀ δ goal : ℝ} {L₀ : ℕ} (hc : power < cost)
    (ha : 0 < α) (hC : 0 ≤ C₀) (hr : C₀+5 ≤ power) (hp : power+1 ≤ goal)
    (hδ : δ ≤ goal) (he : 4 ≤ L₀)
    {I₀ Jbase ι ξ : Type} [Fintype I₀] [Fintype Jbase] [Fintype (Col ι ξ)]
    (ix : Fin d ≃ Col ι ξ) {nv : ℕ} (hv : Fintype.card (MarkParam I₀ Jbase) + 3*(d+1) ≤ nv)
    (hzC : 3*(10*z')+1 ≤ C₀) (hzC' : 2*(10*z'+1)+1 ≤ C₀)
    (selected : ∀ᶠ i in atTop, ConditionedAt word w (F i) (pool i) p j (n i) (q i)) :
    ∀ᶠ i in atTop,
    let M := sampledIndex (F i) (pool i) (q i)
    let R := smoothR M
    let A := auxU j M
    let N := M^j
    let x := gridY M
    let J := jetOrder M
    let b := d^j
    let β := Fin ⌈X M^3⌉₊
    let k := j*(⌈X M^3⌉₊*d)
    let J₀ := M*⌈R⌉₊^(j+65)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [Nonempty β] [NeZero N] (haux : q i ∣ N) (hdv : ∀ l : ↥(pool i), l.val ∣ N)
      (C : ∀ l : ↥(pool i), Submodule (ZMod l.val) ((Fin j → I) → ZMod l.val))
      (h : ∀ l, IsCompl (reducedEquationLattice l.val (F i)) (C l))
      (z : ∀ l, C l →ₗ[ZMod l.val] reducedEquationLattice l.val (F i))
      (idx : Fin k ≃ Fin j × β × Fin d),
    let S := samplingSubgroup word (pool i) haux hdv (fun l => pulledGraph (h l) (z l))
    let e := Equiv.arrowCongr (Equiv.refl (Fin j)) equ
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin j → Fin d) → ZMod N))
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    let total := b*full.card
    let s := gridS j M
    let H := Fintype.card Y
    let D := Fintype.card (sliceData H total N s)
    let T := log D + log H + 1 + 7*log 2 + 600*log A
    let r := ⌈exp T⌉₊
    let a := uniformActive (N^total) r V₀
    let ρ := ⌊(a:ℝ)*r*H*((A:ℝ)^500)⁻¹⌋₊
    ∀ (W logCost : ℝ),
    let P := Q484.Scales.precision α M (deg i)
    let B := P*R^C₀
    let len := j*(3*2^j)
    let bits₀ := gridBits A ⌊W⌋₊ ⌈logCost⌉₊
    W ≤ (M:ℝ)*R^C₀ → logCost ≤ (M:ℝ)*R^C₀ →
    let B₁ := (2:ℝ)^(P*R^(3*(10*z')+1))
    let b₁ := (2:ℝ)^(P*R^(2*(10*z'+1)+1))
    ∀ (degree : ℕ) (mass₀ : ℝ), 
      mass₀ ≤ (2:ℝ)^B → (degree:ℝ) ≤ B →
    let size : ℕ := A^100*((total*s+2)*(len*(j*degree)))+1
    let M₀ := gridM A ⌊W⌋₊
    let T₀ := gridT A ⌈logCost⌉₊
    let bits := total*s
    let s₀ := total*s
    let r₀ := e
    ∀ {K : Type} [Field K] [NumberField K]
      (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
      (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
      (χ₀ : G → G →* Kˣ) (hχ : ∀ a b : G, (χ₀ a b : K) = ζ ^ (∑ i, a.toAdd i * b.toAdd i).val),
    let χ := fun _ : Fin j × β => χ₀
    let q := fun _ : Fin j × β => fun x : G => x.toAdd
    let Ξ := (Fin s₀ × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let side := ⌊(M:ℝ)*(deg i:ℝ)^(2*α)*R^C'⌋₊
    let tol := (2:ℝ)^(-3*precision α M (deg i)*R^goal)
    let _ : AddCommGroup (Multiplicative (Fin d → ZMod N)) :=
      inferInstanceAs (AddCommGroup (Fin d → ZMod N))
    ∀ [Fintype (BoundedFrequency d M)]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base K]
    (ell : ℕ) [Fact ell.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(ell : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation K)
    (hr : 2 ≤ R) (c rightCost : ℕ) (hc : (rightCost:ℝ) ≤ R^64) (costU recv arch : ℝ)
    (coeffs : (BoundedFrequency d M) → G → (Fin d → ℕ) → K)
    (data : jetRowCosts ell place J₀ (fun u y k (_ : Unit) => coeffs u y k) R c costU recv arch)
    {Row Slot : Type} [Fintype Row] [DecidableEq Row] [Fintype Slot] [DecidableEq Slot]
    [Fintype (Col Row Slot)] [DecidableEq (Col Row Slot)]
    [Nonempty (JetIndex d J₀)]
    (row col : Slot → Row)
    (poly : (BoundedFrequency d M) → G → (Fin d → ℕ) → MvPolynomial (MarkParam Row Slot) K)
    (polyCost polyRecv polyArch : ℝ)
    (pdata : jetRowCosts ell place J₀ (fun u y k mulT => (poly u y k).coeff mulT) R rightCost polyCost polyRecv polyArch)
    (hv : 0 ≤ recvHeight)
    (recvPrec amp : ℝ) (hP : 0 ≤ recvPrec) (hM : 0 ≤ amp)
    (hsize : recv ≤ amp) (hbc : recvHeight + R^192 ≤ amp),
    let placesT := ↥(primesOverFinset place (𝓞 K))
    let matIndex := JetIndex d J₀ × G
    let recvK := receiveField K ell place
    let σ := fun v : placesT => algebraMap K (recvK v)
    let rawJet := fun u => productJet J₀ (coeffs u)
    ∀ (ev : ∀ v : placesT, MarkParam Row Slot → recvK v) (shift : placesT → Equiv.Perm G)
      (except : placesT → (BoundedFrequency d M) → Finset G),
    let oper := fun v u => waveShear (productPerm d J₀ (shift v)) (productJet J₀ (poly u))
    let maskT := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let expT := ⌈amp / (Real.log ell / Real.log 2)⌉₊
    let mulT := 2 * expT + ⌈40 * recvPrec / (Real.log ell / Real.log 2)⌉₊ + 1
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ →
      ‖σ v (coeffs u y j) - MvPolynomial.eval (ev v)
        (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*recvPrec)) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ → ‖σ v (coeffs u y j)‖ ≤ (2:ℝ)^recvHeight) →
    ∀ {maxDeg : ℕ}, (∀ u y k, (∑ t, k t) ≤ J₀ → (poly u y k).totalDegree ≤ maxDeg) →
    (deleted:ℝ)*R^31 ≤ Fintype.card matIndex → 2+2*(c:ℝ)+4*(rightCost:ℝ) ≤ R →
    let archT := (2:ℝ)^polyArch
    let costT := 2 * polyCost
    ∃ corr : Matrix matIndex matIndex K, ((1 - corr).rank : ℝ) * R^31 ≤ (Fintype.card matIndex : ℝ) * (2 * (rightCost:ℝ)) ∧
    let sheared := fun v => waveShear (productPerm d J₀ (shift v)) corr
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card matIndex : ℝ) * (Real.exp (ballThreshold K) * (ell:ℝ)^mulT / (ell:ℝ)^expT)^2
    let costLift := 2 * (expT:ℝ) * Real.log ell + Real.log (max 1 archLift)
    ∃ left : Matrix matIndex matIndex K, ∃ lift : placesT → (BoundedFrequency d M) → Matrix matIndex matIndex K,
    let replaced : placesT → (BoundedFrequency d M) → Matrix matIndex matIndex (MvPolynomial (MarkParam Row Slot) K) := fun v u => eraseRows (maskT v u) (oper v u) * (sheared v).map (MvPolynomial.C : K →+* MvPolynomial (MarkParam Row Slot) K) + (lift v u).map MvPolynomial.C
    let family : K → Prop := fun z => ∃ v u i j m₀, (replaced v u i j).coeff m₀ = z
    ((∀ v u i j, (replaced v u i j).totalDegree ≤ maxDeg) ∧
    (∀ v (τ : K →ₐ[ℚ] ℂ) u i, ∑ j, nodeMass τ 1 (replaced v u i j) ≤
        (Fintype.card matIndex:ℝ) * (((maxDeg:ℝ)+1)^Fintype.card (MarkParam Row Slot) * (archT + archLift))) ∧
    (∃ E : Ideal (𝓞 K), E ≠ ⊥ ∧ normalizedLogNorm E ≤ costU + costT + 2 * (expT:ℝ) * Real.log ell ∧
      (∀ v u i j, gridIdealClear E (replaced v u i j)) ∧
      (∀ u i j, IdealClears E ((rawJet u * left) i j))) ∧
    (∀ v u i j, ∃ t : 𝓞 K, ((ell^(2*expT):ℕ):K) * lift v u i j = algebraMap (𝓞 K) K t) ∧
    ((1 - left).rank : ℝ) * R^31 ≤ (Fintype.card matIndex : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, (lift v u).rank ≤ deleted + (1 - left).rank + (1 - corr).rank) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card matIndex : ℝ) * (2 * (c:ℝ) + 2 * (rightCost:ℝ))) ∧
    (∀ (τ : K →+* ℂ) u i j, ‖τ ((rawJet u * left) i j)‖ ≤ archU) ∧
    (∀ v (τ : K →+* ℂ) u i j m₀, ‖τ ((replaced v u i j).coeff m₀)‖ ≤ archT + archLift) ∧
    jointEnvelope family (costT + costLift + Real.log 2) ∧
    jointEnvelope (fun z => (∃ u i j, (rawJet u * left) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) ∧

    jointEnvelope (fun z => ∃ u i j, (rawJet u * left) i j = z) costU ∧
    (∀ v u i j, localPair ((2:ℝ)^amp) ((2:ℝ)^(-40*recvPrec)) (σ v ((rawJet u * left) i j))
      (eval (ev v) (MvPolynomial.map (σ v) ((replaced v u i j))))) ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K]
      (r : ℕ) (marks : MarkIndex Row Slot → ℤ)
      {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List (BoundedFrequency d M)),
      Q484.Signed.Direct.TrimmedSample (Base := L) row col r marks H₀ N radius digits recvK σ ev
        replaced (fun u => rawJet u * left) 1
        (fun _ => waveShear (Equiv.refl matIndex) (1 : Matrix matIndex matIndex K)) (fun _ _ => 0) 0 1 1 amp recvPrec) ∧
    ∀ {Lbase : Type} [Field Lbase] [Algebra Lbase K] [Algebra Lbase ℂ]
      (w' : (Fin j → Fin d) → MvPolynomial (MarkParam Row Slot) K)
      (pick : Fin s₀ × Bool → Fin j → β × Fin d) (t₀ : Fin s₀ × Bool),
    let π := fun v => productPerm d J₀ (shift v)
    let op := fun v u => waveShear (π v) (productJet J₀ (poly u))
    let expand : Ξ → List (SingleAlphabet (Fin j × β) d M) := rawExpansion (m:=M) idx pick t₀
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let repl := fun v u => eraseRows (mask v u) (op v u) * (waveShear (π v) corr).map
      (MvPolynomial.C : K →+* MvPolynomial (MarkParam Row Slot) K) + (lift v u).map MvPolynomial.C
    let letters := fun v => modelReplacement P₀ full M J J₀ (fun _ => repl v) w' χ ζ q
    let polyL := fun v l => ((expand l).map (letters v)).prod
    let rank := coordinateRank H total N s x ((Fintype.card X:ℝ)/R^10)
    (∀ v₀ : placesT, ∀ (node : (MarkParam Row Slot) → Fin size) (φ : K →ₐ[Lbase] ℂ),
      ∃ (g₀ : CoordinateAut I N) (M₁ : Matrix (Fin d) (Fin d) ℂ)
        (Wmax : ℝ) (L H bits : ℕ)
        (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
        (Ω : Set (Fin d → ℝ)) (η : ℝ) (σ : Type) (chartMap : (Fin d → ℂ) → σ → ℂ),
      Wmax ≤ 2^(precision α M (deg i)*R^(10*z')) ∧
      (
      let t₀ := Fintype.card (Fin j × β)
      let mass := (2*(M:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ R ∧ 4*⌈R⌉₊^3*t₀ ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin j × β × Fin d) → 4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ M^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^bits*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^bits)^(t₀-1) ≤ (2:ℝ)^(-3*(precision α M (deg i))*R^goal))) ∧
      L ≤ M ^ 2 ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      (∀ y ∉ chart, keep y) ∧
      (∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) ∧
      (let y := fun i => ((node i).val : K)
       let perm := (curveBoxTransport (entry77NodeBoxMatrix N equ g₀).val (entry77NodeBoxMatrix N equ g₀).isUnit).toEquiv
      retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial (φ.toRingHom) 1 chartMap) ∧
      ∀ u, ∃ p : MvPolynomial σ K,
        retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial (φ.toRingHom) p chartMap) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          φ.toRingHom (MvPolynomial.eval y (poly u (shift v₀ a) i)) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (φ.toRingHom) p chartMap)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) ∧
      let ι := Fin j → I
      let Sg := S.map (orderedTensor (ZMod N) (I) j g₀).toAddEquiv.toAddMonoidHom
      let B := fun _ : Fin j => M₁
      let direction := fun l => φ.toRingHom (MvPolynomial.eval (fun i => ((node i).val : K)) (w' l))
      ∃ (n₀ : ℕ) (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
        (B' : Matrix (Fin n₀) ι ℤ) (L : Fin j → Matrix (Fin d) (Fin d) ℂ) (u : Fin n₀ → ℂ),
      let v := fun t y => A' (enum y) t
      0 < n₀ ∧ n₀ ≤ b ∧ B' * A' = 1 ∧
      (∀ g, ‖direction g‖ ≤ (M:ℝ)^E) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^E) ∧
      (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^E) ∧ (∀ t, ‖u t‖ ≤ (2:ℝ)^(M^2)) ∧
      (∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(M^4))⁻¹) ∧
      Sg.index = M ∧
      (deg i : ℝ)^((1/2:ℝ) + 2*α*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤
        ((Sg ⊔ (ColumnMap N A').range).index : ℝ)) →
    ∃ digitsOf : Fin s₀ × Bool → ℤ → List Ξ,
      (∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter M l ∧ (t,l) = q) ∧
      (∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
        ∃ d : Fin j → ℤ, digitsOf t z = (digitLetters M d).map (fun l => (t,l))) ∧
      (∀ l, (expand l).length ≤ j) ∧
    (∀ v ∈ (primesOverFinset place (𝓞 K)), ∀ (node : (MarkParam Row Slot) → Fin size) (φ : K →ₐ[Lbase] ℂ),
    OrbitFiber (m₂:=M) (fun l => (streamLetters (primesOverFinset place (𝓞 K)) polyL v l).map (MvPolynomial.eval (fun i => ((node i).val : K))))
      φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) A rank x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision α M (deg i)*R^(3*(10*z')+1)))
      ((2:ℝ)^(precision α M (deg i)*R^(2*(10*z'+1)+1))) (tol+tol)) ∧
    ∃ (hs : 0 < total*s) (hu : 40 ≤ (A:ℝ)) (hsU : ((total*s:ℕ):ℝ) ≤ A),
    rank ≤ ⌊(Fintype.card X:ℝ)/(2*(A:ℝ)^500)⌋₊ ∧ rank ≤ 2^A ∧
    ∃ t : ℕ, M ≤ t ∧ (t:ℝ) ≤ P*R^power ∧
    (1+(Fintype.card X:ℝ)*(max 1 mass₀)^j)^len * (max 1 (size:ℝ))^(len*(j*degree)) ≤ 2^t ∧
    ((2:ℝ)^((M:ℝ)^(10:ℝ))) ≤ (2:ℝ)^(M^10) ∧ B₁ ≤ 2^t ∧ b₁ + (tol+tol) ≤ 2^t ∧
    tol+tol ≤ (2:ℝ)^(-(P/2*R^δ) -
      (((t:ℝ)+((t*4:ℕ):ℝ))*((bits:ℝ)+1)+bits+t+2+(len:ℝ)+((t:ℝ)+t)*(len:ℝ))) ∧
    3 ≤ t ∧ 2*A+2*M₀+T₀+1 ≤ t ∧ ((waveIndices x).card:ℝ) ≤ 2^t ∧
    (rank:ℝ) ≤ 2^t ∧ (Fintype.card X:ℝ) ≤ 2^t ∧ (Fintype.card Y:ℝ) ≤ 2^t ∧
    ((Fintype.card X:ℝ)^(bits+1) * (2^M₀ + 2 / (2 : ℝ)^bits₀)^2 *
        (((waveIndices x).card:ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((2:ℝ)^logCost)) +
          (rank:ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*A+2*M₀+T₀+1) + 2 / (2 : ℝ)^bits₀))^bits ≤
        1 + Real.sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin D))) *
          (2:ℝ)^((M:ℝ)*R^cost)) ∧
    bits ≤ A ∧ D ≤ 2^A ∧ log D / log 2 ≤ (A:ℝ) ∧
    0 ≤ (planar.stations hs hu hsU).scale ∧ (planar.stations hs hu hsU).scale ≤ 3 ∧
    Fintype.card (Fin (Fintype.card (Fin a)) × (Fin r × Y)) + Fintype.card (Fin ρ) ≤ 2^(2*A^2) ∧
    (M:ℝ) ≤ P / 2 ∧ size ≤ M^L₀ ∧
    Fintype.card (MarkParam (I₀ ⊕ Option (Col ι ξ)) Jbase) ≤ nv := by
  let e := Equiv.arrowCongr (Equiv.refl (Fin j)) equ
  filter_upwards [entry76JinFiberBudgetCorrected22 hj hd equ C' z' hz E planar scale hc ha
    hC hr hp hδ he ix hv hzC hzC' selected] with i run
  intro M R A N x J b β k J₀ G nb nz haux hdv C h z idx S e' P₀ P₁ W₀ W full X Y V₀ total s H D T r a ρ
  intro Wexp logCost P B len bits₀ hw hlog B₁ b₁ degree mass₀ hmass hdg
  intro size M₀ T₀ bits s₀ r₀ K _ _ τ₀ ζ hζ h₀ χ₀ hχ χ q₂ Ξ side tol addG _
  intro Base _ _ _ ell _ place _ _ recvHeight fw hr' c rightCost hrc costU recv arch coeffs data
  intro Row Slot _ _ _ _ _ _ _ row col poly polyCost polyRecv polyArch pdata hv' recvPrec amp hP hM hsize hbc
  intro placesT matIndex recvK σ rawJet ev shift except oper maskT expT mulT deleted hbad ht hraw maxDeg hp' hd' hcost archT costT
  have splitResult := entry75JinSplitMeasured (I:=G) (J:=J₀) ell place recvHeight fw R hr'
    c rightCost hrc costU recv arch coeffs data row col poly polyCost polyRecv polyArch pdata
    hv' recvPrec amp hP hM hsize hbc ev shift except deleted hbad ht hraw hp'
  obtain ⟨corr,ht',left,lift,rest⟩ := splitResult
  refine ⟨corr,ht',left,lift,rest,?_⟩
  intro Lbase _ _ _ w' pick t₀
  exact run haux hdv C h z idx Wexp logCost hw hlog degree mass₀ hmass hdg
    τ₀ ζ hζ h₀ χ₀ hχ (Lbase:=Lbase) (primesOverFinset place (𝓞 K)) shift
    (fun _ => poly) w' pick (c:=c) (deleted:=deleted) (rightCost:=rightCost)
    corr except lift hbad ht' rest.2.2.2.2.2.2.1 hd' hcost t₀

#print axioms entry76JinFiberMeasured22
end Q484.NodeVary
