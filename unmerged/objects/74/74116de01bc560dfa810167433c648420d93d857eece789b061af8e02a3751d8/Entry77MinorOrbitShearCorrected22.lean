import Q484.Katz.Entry77ShearEvalCorrected22
import Q484.Katz.Entry77MinorStage
import Q484.Katz.Entry77MinorPackFiber
open Q484.Katz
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

theorem entry77MinorOrbitShearCorrected22 {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (j d : ℕ) (hj : 2 ≤ j) (C z a₀ : ℝ) (hz : 2*((j:ℝ)+65) ≤ z) (ha₀ : 0 < a₀) (hd : 0 < d) (e : ℕ) (power : ℝ) (hp : 0 ≤ power)
    {I : Type} [Fintype I] [DecidableEq I] (h : Fin d ≃ I) (emb : Fin 5 ↪ Entry77V) :
    ∀ᶠ i in atTop, 
    let M := seq i
    let R := smoothR M
    let A := auxU (j) M
    let N := M^(j)
    let x := gridY M
    let J := jetOrder M
    let b := d^(j)
    let β := Fin ⌈X M^3⌉₊
    let k := (j)*(⌈X M^3⌉₊*d)
    let J₀ := M*⌈R⌉₊^((j)+65)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [Nonempty β] [NeZero N] (S₀ : AddSubgroup ((Fin j → I) → ZMod N)), S₀.index = M →
    ∀ (idx : Fin k ≃ Fin j × β × Fin d),
    let r₀ := Equiv.arrowCongr (Equiv.refl (Fin j)) h
    let P₀ := allowedLabels β (↑(S₀.map (targetEquiv N r₀).toAddMonoidHom) : Set ((Fin j → Fin d) → ZMod N))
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
    let s₀ := total*s
    ∀ {K : Type} [Field K] [NumberField K]
      (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
      (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
      (χ₀ : G → G →* Kˣ) (hχ : ∀ a b : G, (χ₀ a b : K) = ζ ^ (∑ i, a.toAdd i * b.toAdd i).val),
    let χ := fun _ : Fin j × β => χ₀
    let q := fun _ : Fin j × β => fun x : G => x.toAdd
    let Ξ := (Fin s₀ × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let side := ⌊(M:ℝ)*(deg i:ℝ)^(2*a₀)*R^C⌋₊
    let tol := (2:ℝ)^(-3*precision a₀ M (deg i)*R^power)
    ∀ {L₀ : Type} [Field L₀] [Algebra L₀ K] [Algebra L₀ ℂ] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (shift : ↥places → Equiv.Perm G)
    (poly : ↥places → BoundedFrequency d M → G → (Fin d → ℕ) → MvPolynomial Entry77V K)
    (w : (Fin j → Fin d) → MvPolynomial Entry77V K)
    (slot : Fin s₀ × Bool → Fin j ↪ Fin k)
    (pick : Fin s₀ × Bool → Fin j → β × Fin d)
    {c deleted : ℕ} {rightCost : ℕ}
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (except : ↥places → BoundedFrequency d M → Finset G)
    (lift : ↥places → BoundedFrequency d M → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (hbad : ∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted)
    (ht : ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(rightCost:ℝ)))
    (hl : ∀ v u, ((lift v u).rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 +
      (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)+2*(rightCost:ℝ)))
    (hd' : (deleted:ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G))
    (hc : 2+2*(c:ℝ)+4*(rightCost:ℝ) ≤ R)
    (t₀ : Fin s₀ × Bool),
    let π := fun v => productPerm d J₀ (shift v)
    let op := fun v u => waveShear (π v) (productJet J₀ (poly v u))
    let expand : Ξ → List (SingleAlphabet (Fin j × β) d M) := rawExpansion (m:=M) idx pick t₀
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let repl := fun v u => eraseRows (mask v u) (op v u) * (waveShear (π v) corr).map
      (MvPolynomial.C : K →+* MvPolynomial Entry77V K) + (lift v u).map MvPolynomial.C
    let letters := fun v => modelReplacement P₀ full M J J₀ (fun _ => repl v) w χ ζ q
    let polyL := fun v l => ((expand l).map (fun z => (letters v z).map (entry77Subst emb))).prod
    let loss := ⌊(Fintype.card X:ℝ)/R^30⌋₊
    (∀ v₀ : ↥places, ∀ (node : Entry77V → Fin size) (φ : K →ₐ[L₀] ℂ),
      ∃ (g₀ : CoordinateAut I N) (M₁ : Matrix (Fin d) (Fin d) ℂ)
        (Wmax : ℝ) (L H bits : ℕ)
        (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
        (Ω : Set (Fin d → ℝ)) (η : ℝ) (σ : Type) (chartMap : (Fin d → ℂ) → σ → ℂ),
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
      (let y := entry77ShearPt (F:=K) emb node
       let perm := (curveBoxTransport (entry77NodeBoxMatrix N h g₀).val (entry77NodeBoxMatrix N h g₀).isUnit).toEquiv
      retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial (φ.toRingHom) 1 chartMap) ∧
      ∀ u, ∃ p : MvPolynomial σ K,
        retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial (φ.toRingHom) p chartMap) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          φ.toRingHom (MvPolynomial.eval y (poly v₀ u (shift v₀ a) i)) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (φ.toRingHom) p chartMap)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) ∧
      let ι := Fin j → I
      let Sg := S₀.map (orderedTensor (ZMod N) (I) j g₀).toAddEquiv.toAddMonoidHom
      let B := fun _ : Fin j => M₁
      let direction := fun l => φ.toRingHom (MvPolynomial.eval (entry77ShearPt emb node) (w l))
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
    ∀ v ∈ places, ∀ (node : Entry77V → Fin size) (φ : K →ₐ[L₀] ℂ),
    OrbitFiber (m₂:=M) (fun l => (streamLetters places polyL v l).map (MvPolynomial.eval (fun i => ((node i).val : K))))
      φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision a₀ M (deg i)*R^(3*(10*z)+1)))
      ((2:ℝ)^(precision a₀ M (deg i)*R^(2*(10*z+1)+1))) (tol+tol) := by
  filter_upwards [streamBoxFiber scale j d hj C z a₀ hz ha₀ hd e power hp, entry77MinorPackActual scale hj hd
    (Equiv.arrowCongr (Equiv.refl (Fin j)) h)] with i run box
  intro M R A N x J b β k J₀ G nb nz S₀ hi idx r₀ P₀ P₁ W₀ W full X Y V₀ total s H₀ D T r a s₀
  obtain ⟨hx,hx₀,hcard,_,_,_,hu,_,_,_,_,_,_,_,_,hr,hn,hrT,hT,hvol,ha,hscale⟩ := box S₀ hi idx
  intro K _ _ τ₀ ζ hζ h₀ χ₀ hχ χ q Ξ side tol L₀ _ _ _ size places shift poly w slot pick
  intro c deleted rightCost corr except lift hbad ht hl hd' hc t₀ π op expand mask repl letters polyL loss
  intro models
  intro r₁ hrank
  have hstage : 1 ≤ A := by
    have hA : (40:ℝ) ≤ A := hu
    have hA' : 40 ≤ A := by exact_mod_cast hA
    omega
  have hsize : Fintype.card (Fin a) * Fintype.card (Fin r) * Fintype.card Y ≤ 2^A := by
    simpa only [Fintype.card_fin] using ha
  have hlen : ∀ l, (expand l).length ≤ j := by
    rintro ⟨t,z⟩
    cases z with
    | inl z => simp [expand,rawExpansion]
    | inr b => simpa [expand,rawExpansion] using (Nat.le_trans (by decide : 1 ≤ 2) hj)
  let base := fun v (node : Entry77V → Fin size) l =>
    (modelReplacement P₀ full M J J₀ (fun _ => op v) w χ ζ q l).map (MvPolynomial.eval (entry77ShearPt emb node))
  let Z := fun v node l => ((expand l).map (base v node)).prod
  refine entry77ShearFiberCorrected22 (rightCost:=rightCost) (K:=K) (β:=β) (G:=G) (k:=j) (d:=d) (N:=N)
    (Ξ:=Ξ) (n:=j) (s:=s₀) (U:=A) (c:=c) (deleted:=deleted) (R:=R)
    (L:=L₀) (size:=size) (m₂:=M) (Y:=Y) (A:=Fin a) (I:=Fin r)
    (bound:=(2:ℝ)^((M:ℝ)^(10:ℝ))) (B₁:=(2:ℝ)^(precision a₀ M (deg i)*R^(3*(10*z)+1)))
    (b₁:=(2:ℝ)^(precision a₀ M (deg i)*R^(2*(10*z+1)+1))) (α:=tol+tol)
    (r₁:=r₁) (x:=x) emb places P₀ full M J J₀ op w χ ζ q (smoothR_pos M) corr π except lift hbad ht hl hd' hc
    expand hlen (fun t l => (t,l)) hstage hsize ?_
  refine run (K:=K) (G:=G) (s:=s₀) (L₀:=L₀) (V:=Entry77V) (size:=size)
    (r₁:=r₁ + (waveIndices x).card * (j * (3 * 2^j) * (j*loss)))
    (total:=total) (r:=r) P₀ places Z t₀ T hr rfl hn hrT hT hx hx₀ hvol hcard ha hscale ?_ hrank
  intro v₀ node φ
  obtain ⟨g₀,M₁,Wmax,L,H,bits,bad,chart,keep,Ω,η,σ,chartMap,hmax,budget,hL,hsmall,hchart,hk,hpoint,hjet,n₀,A',enum,B',inv,u,hn₀,hnb,hinv,hdir,hi,hB,hI,hu,happrox,hindex,hprod⟩ := models v₀ node φ
  refine ⟨(Fin j → I),inferInstance,n₀,A',enum,B',r₀,
    S₀.map (orderedTensor (ZMod N) (I) j g₀).toAddEquiv.toAddMonoidHom,
    (fun _ => M₁),inv,(fun l => φ.toRingHom (MvPolynomial.eval (entry77ShearPt emb node) (w l))),u,Wmax,
    hn₀,hnb,hinv,hdir,hi,hB,hI,hu,happrox,hmax,?_,hindex,hprod⟩
  exact Q484.JointCrystal.entry77NodeSharpStage (r:=j) h (MonoidHom.id (CoordinateAut I N)) M₁ M J S₀ τ₀ ζ hζ h₀ idx slot J₀ side R
    (precision a₀ M (deg i)) power Wmax (fun _ => φ.toRingHom) (entry77ShearPt emb node) (shift v₀) (poly v₀) w pick t₀ χ₀ hχ
    L H bits budget hL bad chart keep hsmall hchart hk hpoint chartMap (fun g => g = g₀) (by intro g hg; subst g; exact hjet) g₀ rfl

#print axioms entry77MinorOrbitShearCorrected22
end Q484.NodeVary


