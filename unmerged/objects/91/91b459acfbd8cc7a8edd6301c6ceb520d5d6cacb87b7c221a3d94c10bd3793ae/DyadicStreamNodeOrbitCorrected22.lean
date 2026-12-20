import Q484.SingleCrystal.DyadicStreamNodeSharpStage
import Q484.SingleCrystal.DyadicStreamBoxModelCorrected22
import Q484.SingleCrystal.DyadicStreamLetterExpansion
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

theorem streamNodeOrbitFiberCorrected22 {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (p d : ℕ)  (hj : 2 ≤ (2*p)) (C z a₀ : ℝ) (hz : 2*(((↑(2*p:ℕ)):ℝ)+65) ≤ z) (ha₀ : 0 < a₀) (hd : 0 < d) (e : ℕ) (power : ℝ) (hp : 0 ≤ power) :
    ∀ᶠ i in atTop, 
    let j := 2*p
    let M := seq i
    let R := smoothR M
    let A := auxU (2*p) M
    let N := M^(2*p)
    let x := gridY M
    let J := jetOrder M
    let b := d^(2*p)
    let β := Fin ⌈X M^3⌉₊
    let k := (2*p)*(⌈X M^3⌉₊*d)
    let J₀ := M*⌈R⌉₊^((2*p)+65)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ {K : Type} [Field K] [NumberField K] [Nonempty β] [NeZero N]
      {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I]
      (h : Fin d ≃ Q484.CrystalFull.Letter I)
      (ρ : Γ →* CoordinateAut (Q484.CrystalFull.Letter I) N)
      (M₁ : Matrix (Fin d) (Fin d) ℂ)
      (S₀ : AddSubgroup ((Fin j → Q484.CrystalFull.Letter I) → ZMod N))
      (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
      (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
      (χ₀ : G → G →* Kˣ) (hχ : ∀ a b : G, (χ₀ a b : K) = ζ ^ (∑ i, a.toAdd i * b.toAdd i).val)
      (ψ : Γ → K →+* ℂ) {s : ℕ},
    let r₀ := Equiv.arrowCongr (Equiv.refl (Fin j)) h
    let P₀ := allowedLabels β (S₀.map (targetEquiv N r₀).toAddMonoidHom : Set _)
    let χ := fun _ : Fin j × β => χ₀
    let q := fun _ : Fin j × β => fun x : G => x.toAdd
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := (Fin s × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    let side := ⌊(M:ℝ)*(deg i:ℝ)^(2*a₀)*R^C⌋₊
    let tol := (2:ℝ)^(-3*precision a₀ M (deg i)*R^power)
    ∀ {L₀ V : Type} [Field L₀] [Algebra L₀ K] [Algebra L₀ ℂ] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (shift : ↥places → Equiv.Perm G)
    (poly : ↥places → BoundedFrequency d M → G → (Fin d → ℕ) → MvPolynomial V K)
    (w : (Fin j → Fin d) → MvPolynomial V K)
    (slot : Fin s × Bool → Fin j ↪ Fin k)
    (idx : Fin k ≃ Fin j × β × Fin d) (pick : Fin s × Bool → Fin j → β × Fin d)
    {c deleted : ℕ} {rightCost : ℕ} (hR : 0 < R)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (except : ↥places → BoundedFrequency d M → Finset G)
    (lift : ↥places → BoundedFrequency d M → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (hbad : ∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted)
    (ht : ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(rightCost:ℝ)))
    (hl : ∀ v u, ((lift v u).rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 +
      (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)+2*(rightCost:ℝ)))
    (hd' : (deleted:ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G))
    (hc : 2+2*(c:ℝ)+4*(rightCost:ℝ) ≤ R) (hstage : 1 ≤ A)
    (t₀ : Fin s × Bool)
    {total r : ℕ} (T : ℝ) (hr : 0 < r) (hsel : total = b*full.card)
    (hn : j*(3*2^j) ≤ A) (hrT : (r:ℝ) ≤ 2*Real.exp T)
    (hT : Real.exp T ≤ (deg i:ℝ)^(((1/2:ℝ)/4)*(full.card:ℝ)))
    (hx : 0 < Fintype.card X) (hx₀ : Fintype.card X ≤ 2^(A/2)),
    let π := fun v => productPerm d J₀ (shift v)
    let op := fun v u => waveShear (π v) (productJet J₀ (poly v u))
    let a := uniformActive (N^total) r V₀
    let expand : Ξ → List (SingleAlphabet (Fin j × β) d M) := rawExpansion (m:=M) idx pick t₀
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let repl := fun v u => eraseRows (mask v u) (op v u) * (waveShear (π v) corr).map
      (MvPolynomial.C : K →+* MvPolynomial V K) + (lift v u).map MvPolynomial.C
    let letters := fun v => modelReplacement P₀ full M J J₀ (fun _ => repl v) w χ ζ q
    let polyL := fun v l => ((expand l).map (letters v)).prod
    let loss := ⌊(Fintype.card X:ℝ)/R^30⌋₊
    r*V₀^1000 ≤ N^total →
    Fintype.card X = N^total * Fintype.card Y →
    a*r*Fintype.card Y ≤ 2^A →
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 →
    ∀ (Wmax : ℝ) (L H bits : ℕ)
    (budget :
      let t₀ := Fintype.card (Fin j × β)
      let mass := (2*(M:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ R ∧ 4*⌈R⌉₊^3*t₀ ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin j × β × Fin d) → 4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ M^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^bits*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^bits)^(t₀-1) ≤ (2:ℝ)^(-3*(precision a₀ M (deg i))*R^power)))
    (hL : L ≤ M ^ 2)
    (bad chart : Finset ((Fin d → ZMod N))) (keep : (Fin d → ZMod N) → Prop)
    (hsmall : bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hchart : chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hk : ∀ y ∉ chart, keep y)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ)
    {σ : Type} (chartMap : (Fin d → ℂ) → σ → ℂ)
    (event : ↥places → (V → Fin size) → Γ → Prop),
    Wmax ≤ 2^(precision a₀ M (deg i)*R^(10*z)) →
    (∀ v₀ : ↥places, ∀ node : V → Fin size, let y := fun i => ((node i).val : K);       ∀ g₀ : Γ, event v₀ node g₀ → let perm := (curveBoxTransport (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) 1 chartMap) ∧
      ∀ u, ∃ p : MvPolynomial σ K,
        retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) p chartMap) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (MvPolynomial.eval y (poly v₀ u (shift v₀ a) i)) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p chartMap)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) →
    (∀ v₀ : ↥places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ),
      ∃ g₀ : Γ, event v₀ node g₀ ∧ ψ g₀ = φ.toRingHom ∧
      let ι := Fin j → Q484.CrystalFull.Letter I
      let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) j (ρ g₀)).toAddEquiv.toAddMonoidHom
      let B := fun _ : Fin j => M₁
      let direction := fun l => ψ g₀ (MvPolynomial.eval (fun i => ((node i).val : K)) (w l))
      ∃ (n₀ : ℕ) (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
        (B' : Matrix (Fin n₀) ι ℤ) (L : Fin j → Matrix (Fin d) (Fin d) ℂ) (u : Fin n₀ → ℂ),
      let v := fun t y => A' (enum y) t
      0 < n₀ ∧ n₀ ≤ b ∧ B' * A' = 1 ∧
      (∀ g, ‖direction g‖ ≤ (M:ℝ)^e) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^e) ∧
      (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^e) ∧ (∀ t, ‖u t‖ ≤ (2:ℝ)^(M^2)) ∧
      (∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(M^4))⁻¹) ∧
      Sg.index = M ∧
      (deg i : ℝ)^((1/2:ℝ) + 2*a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤
        ((Sg ⊔ (ColumnMap N A').range).index : ℝ)) →
    ∀ {r₁ : ℕ}, r₁ + (waveIndices x).card * (j * (3 * 2^j) * (j*loss)) ≤ Fintype.card X/(2*A^500) →
    ∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ),
    OrbitFiber (m₂:=M) (fun l => (streamLetters places polyL v l).map (MvPolynomial.eval (fun i => ((node i).val : K))))
      φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision a₀ M (deg i)*R^(3*(10*z)+1)))
      ((2:ℝ)^(precision a₀ M (deg i)*R^(2*(10*z+1)+1))) (tol+tol) := by
  filter_upwards [streamBoxModelFiberCorrected22 scale (2*p) d hj C z a₀ hz ha₀ hd e power hp] with i run
  intro j M R A N x J b β k J₀ G K _ _ _ _ Γ I _ _ _ h ρ M₁ S₀ τ₀ ζ hζ h₀ χ₀ hχ ψ s
  intro r₀ P₀ χ q P₁ W₀ W full X Ξ Y V₀ side tol L₀ V _ _ _ size places shift poly w slot idx pick
  intro c deleted rightCost hR corr except lift hbad ht hl hd' hc hstage t₀
  intro total r T hr hsel hn hrT hT hx hx₀ π op a expand mask repl letters polyL loss
  intro hs hcard hsize hscale Wmax L H bits budget hL bad chart keep hsmall hchart hk Ω η hpoint σ chartMap event hmax hjet models
  intro r₁ hrank
  refine run (rightCost:=rightCost) (K:=K) (G:=G) (s:=s) (L₀:=L₀) (V:=V) (size:=size) P₀ places op w χ ζ q idx pick
    hR corr π except lift hbad ht hl hd' hc hstage t₀ T hr hsel hn hrT hT hx hx₀ hs hcard hsize hscale ?_ hrank
  intro v₀ node φ
  obtain ⟨g₀,hev,hφ,n₀,A',enum,B',inv,u,hn₀,hnb,hinv,hdir,hi,hB,hI,hu,happrox,hindex,hprod⟩ := models v₀ node φ
  refine ⟨(Fin j → Q484.CrystalFull.Letter I),inferInstance,n₀,A',enum,B',r₀,
    S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) j (ρ g₀)).toAddEquiv.toAddMonoidHom,
    (fun _ => M₁),inv,(fun l => ψ g₀ (MvPolynomial.eval (fun i => ((node i).val : K)) (w l))),u,Wmax,
    hn₀,hnb,hinv,hdir,hi,hB,hI,hu,happrox,hmax,?_,hindex,hprod⟩
  rw [← hφ]
  exact Q484.JointCrystal.streamNodeSharpStage (r:=p) h ρ M₁ M J S₀ τ₀ ζ hζ h₀ idx slot J₀ side R
    (precision a₀ M (deg i)) power Wmax ψ (fun i => ((node i).val : K)) (shift v₀) (poly v₀) w pick t₀ χ₀ hχ
    L H bits budget hL bad chart keep hsmall hchart hk hpoint chartMap (event v₀ node) (hjet v₀ node) g₀ hev

#print axioms streamNodeOrbitFiberCorrected22
end Q484.NodeVary


