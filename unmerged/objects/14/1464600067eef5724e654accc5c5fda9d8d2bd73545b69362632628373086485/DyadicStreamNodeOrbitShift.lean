import Q484.SingleCrystal.DyadicStreamNodeSharpStage
import Q484.SingleCrystal.DyadicStreamBoxModel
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

theorem streamNodeOrbitFiberShift {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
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
      {Γ I : Type} [Fintype I] [DecidableEq I]
      (h : Fin d ≃ Q484.CrystalFull.Letter I)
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
    (mat : ↥places → Γ → CoordinateAut (Q484.CrystalFull.Letter I) N)
    (poly : ↥places → BoundedFrequency d M → G → (Fin d → ℕ) → MvPolynomial V K)
    (w : (Fin j → Fin d) → MvPolynomial V K)
    (slot : Fin s × Bool → Fin j ↪ Fin k)
    (idx : Fin k ≃ Fin j × β × Fin d) (pick : Fin s × Bool → Fin j → β × Fin d)
    {c deleted : ℕ} (hR : 0 < R)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (except : ↥places → BoundedFrequency d M → Finset G)
    (lift : ↥places → BoundedFrequency d M → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (hbad : ∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted)
    (ht : ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(0:ℝ)))
    (hl : ∀ v u, ((lift v u).rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 +
      (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)+2*(0:ℝ)))
    (hd' : (deleted:ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G))
    (hc : 2+2*(c:ℝ) ≤ R) (hstage : 1 ≤ A)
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
    ∀ (event : ↥places → (V → Fin size) → Γ → Prop),
    (∀ v₀ : ↥places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ),
      ∃ (g₀ : Γ) (M₁ : Matrix (Fin d) (Fin d) ℂ)
        (Wmax : ℝ) (L H bits : ℕ)
        (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
        (Ω : Set (Fin d → ℝ)) (η : ℝ) (σ : Type) (chartMap : (Fin d → ℂ) → σ → ℂ),
      event v₀ node g₀ ∧ ψ g₀ = φ.toRingHom ∧
      Wmax ≤ 2^(precision a₀ M (deg i)*R^(10*z)) ∧
      (
      let t₀ := Fintype.card (Fin j × β)
      let mass := (2*(M:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ R ∧ 4*⌈R⌉₊^3*t₀ ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin j × β × Fin d) → 4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ M^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^bits*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^bits)^(t₀-1) ≤ (2:ℝ)^(-3*(precision a₀ M (deg i))*R^power))) ∧
      L ≤ M ^ 2 ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      (∀ y ∉ chart, keep y) ∧
      (∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) ∧
      (let y := fun i => ((node i).val : K)
       let perm := (curveBoxTransport (manyNodeBoxMatrix N h (mat v₀ g₀)).val (manyNodeBoxMatrix N h (mat v₀ g₀)).isUnit).toEquiv
      retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) 1 chartMap) ∧
      ∀ u, ∃ p : MvPolynomial σ K,
        retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) p chartMap) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          (ψ g₀) (MvPolynomial.eval y (poly v₀ u (shift v₀ a) i)) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial ((ψ g₀)) p chartMap)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) ∧
      let ι := Fin j → Q484.CrystalFull.Letter I
      let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) j (mat v₀ g₀)).toAddEquiv.toAddMonoidHom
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
  filter_upwards [streamBoxModelFiber scale (2*p) d hj C z a₀ hz ha₀ hd e power hp] with i run
  intro j M R A N x J b β k J₀ G K _ _ _ _ Γ I _ _ h S₀ τ₀ ζ hζ h₀ χ₀ hχ ψ s
  intro r₀ P₀ χ q P₁ W₀ W full X Ξ Y V₀ side tol L₀ V _ _ _ size places shift mat poly w slot idx pick
  intro c deleted hR corr except lift hbad ht hl hd' hc hstage t₀
  intro total r T hr hsel hn hrT hT hx hx₀ π op a expand mask repl letters polyL loss
  intro hs hcard hsize hscale event models
  intro r₁ hrank
  refine run (K:=K) (G:=G) (s:=s) (L₀:=L₀) (V:=V) (size:=size) P₀ places op w χ ζ q idx pick
    hR corr π except lift hbad ht hl hd' hc hstage t₀ T hr hsel hn hrT hT hx hx₀ hs hcard hsize hscale ?_ hrank
  intro v₀ node φ
  have hm := models v₀ node φ
  refine hm.elim fun g₀ hm => ?_
  refine hm.elim fun M₁ hm => ?_
  refine hm.elim fun Wmax hm => ?_
  refine hm.elim fun L hm => ?_
  refine hm.elim fun H hm => ?_
  refine hm.elim fun bits hm => ?_
  refine hm.elim fun bad hm => ?_
  refine hm.elim fun chart hm => ?_
  refine hm.elim fun keep hm => ?_
  refine hm.elim fun Ω hm => ?_
  refine hm.elim fun η hm => ?_
  refine hm.elim fun σ hm => ?_
  refine hm.elim fun chartMap hm => ?_
  refine hm.elim fun hev hm => ?_
  refine hm.elim fun hφ hm => ?_
  refine hm.elim fun hmax hm => ?_
  refine hm.elim fun budget hm => ?_
  refine hm.elim fun hL hm => ?_
  refine hm.elim fun hsmall hm => ?_
  refine hm.elim fun hchart hm => ?_
  refine hm.elim fun hk hm => ?_
  refine hm.elim fun hpoint hm => ?_
  refine hm.elim fun hjet hm => ?_
  refine hm.elim fun n₀ hm => ?_
  refine hm.elim fun A' hm => ?_
  refine hm.elim fun enum hm => ?_
  refine hm.elim fun B' hm => ?_
  refine hm.elim fun inv hm => ?_
  refine hm.elim fun u hm => ?_
  obtain ⟨hn₀,hnb,hinv,hdir,hi,hB,hI,hu,happrox,hindex,hprod⟩ := hm
  refine ⟨(Fin j → Q484.CrystalFull.Letter I),inferInstance,n₀,A',enum,B',r₀,
    S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) j (mat v₀ g₀)).toAddEquiv.toAddMonoidHom,
    (fun _ => M₁),inv,(fun l => ψ g₀ (MvPolynomial.eval (fun i => ((node i).val : K)) (w l))),u,Wmax,
    hn₀,hnb,hinv,hdir,hi,hB,hI,hu,happrox,hmax,?_,hindex,hprod⟩
  rw [← hφ]
  exact Q484.JointCrystal.streamNodeSharpStage (r:=p) h (MonoidHom.id (CoordinateAut (Q484.CrystalFull.Letter I) N)) M₁ M J S₀ τ₀ ζ hζ h₀ idx slot J₀ side R
    (precision a₀ M (deg i)) power Wmax (fun _ => ψ g₀) (fun i => ((node i).val : K)) (shift v₀) (poly v₀) w pick t₀ χ₀ hχ
    L H bits budget hL bad chart keep hsmall hchart hk hpoint chartMap (fun g => g = mat v₀ g₀) (by intro g hg; subst g; exact hjet) (mat v₀ g₀) rfl

#print axioms streamNodeOrbitFiberShift
end Q484.NodeVary





