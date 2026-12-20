import Q484.SingleCrystal.DyadicStreamNodeOrbitVary
import Q484.SingleCrystal.ManyPairNodeModel
namespace Q484.JointCrystal
open Q484.CompareFull Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open Q484.Smooth Q484.General Q484.Scales Q484.Stopping Q484.Upper Q484.Compression Module Filter
open scoped Classical NumberField
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

open Q484.NodeVary Q484.Tensor Q484.FourierCut Q484.Local Q484.Corners Q484.TraceNext Q484.Arch
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open Q484.Mixed Q484.SingleCrystal Q484.Arch Q484.MovingCompare Matrix
set_option exponentiation.threshold 1100
set_option synthInstance.maxSize 8192
theorem manyPairNodeFiber {S I₀ J₁ : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {r b d l : ℕ} (h : Fin d ≃ Letter S) {e : Words S r} {v : Words S r → ℂ}
    {G : Set (Words S r → ℤ)} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ}
    (hr : 0 < r) (hb : 100*(d^(2*r))*(2*r) ≤ b) (c : Words S r → ℚ) (b₀ : ℕ)
    (hs : ∀ᶠ t in atTop, DenseSelectedAt e v G (2*r) l b (d^(2*r)) t (j t) (q t) (pool t))
    (hp : ∀ᶠ t in atTop, pool t = Q484.Main.primeWindowSet (window b t (j t)))
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (U : Frame ℂ) (hf : U.det ≠ 0) (anchor : S → Fin 5 → ℕ) (C z₀ power : ℝ) (hz : 2*(((↑(2*r:ℕ)):ℝ)+65) ≤ z₀) (hpw : 0 ≤ power) :
    ∀ᶠ t in atTop,
    let F := stageSystem v G (d^(2*r)) (level b (d^(2*r))) (cutoff b) t (j t)
    let m := Q484.Main.sampledIndex F (pool t) (q t)
    let N := m^(2*r)
    ∀ {D : ℕ}, 1 ≤ D → ∀ (a : ManyNode S D), manyNodeNat a = anchor →
    equationSpace ℂ F ⊓ LinearMap.ker (rationalFunctional ℂ c) < equationSpace ℂ F →
    ∀ y : ManyNode S D → Words S r → ℂ, (∀ i, y i ∈ equationSpace ℂ F) →
    (∀ i, rationalFunctional ℂ c (y i) = 0) →
    (∀ i, ‖manyPhysicalJet r U (manyGridValue p) a i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
    ∀ [∀ l : ↥(pool t), Fact l.val.Prime] [NeZero N] (hq : q t ∣ N)
        (hl : ∀ l : ↥(pool t), l.val ∣ N)
        (W : ∀ l : ↥(pool t), Submodule (ZMod l.val) (Words S r → ZMod l.val))
        (hc : ∀ l : ↥(pool t), IsCompl (reducedEquationLattice l.val F) (W l))
        (graph : ∀ l : ↥(pool t), W l →ₗ[ZMod l.val] reducedEquationLattice l.val F)
        {K Base : Type} [Field K] [NumberField K] [Field Base] [NumberField Base]
        [Algebra Base K] [IsScalarTower ℚ Base K] [FiniteDimensional Base K] [IsGalois Base K]
        [Algebra Base ℂ] (τ : K →ₐ[ℚ] ℂ) (hτ : ∀ a : Base, τ (algebraMap Base K a) = algebraMap Base ℂ a)
        (ρ : (K ≃ₐ[Base] K) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
        (enum : Fin (d^(2*r)) ≃ Words S r)
        {size : ℕ} (emb : S × Fin 5 ↪ MarkParam I₀ J₁) (hL₀ : size ≤ D+1) (hsize : size ≤ m^b₀),
      let S₀ := samplingSubgroup e (pool t) hq hl (fun l => pulledGraph (hc l) (graph l))
      let deg₀ := Q484.Scales.degree b t (j t)
      let a₀ := 1/(b:ℝ)
      let M := m
      let j := 2*r
      let b := d^j
      let G := Multiplicative (Fin d → ZMod N)
      let ψ := fun g : K ≃ₐ[Base] K => (Q484.Quant.orbitEmbedding τ g).toRingHom
      let w := (streamDirectionGrid h emb r p a K).coeff
      let V := MarkParam I₀ J₁
      let R := smoothR M
      let A := auxU j M
      let x := gridY M
      let J := jetOrder M
      let β := Fin ⌈X M^3⌉₊
      let k := j*(⌈X M^3⌉₊*d)
      let J₀ := M*⌈R⌉₊^(j+65)
      ∀ [Nonempty β]
      (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
      (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
      (χ₀ : G → G →* Kˣ) (hχ : ∀ a b : G, (χ₀ a b : K) = ζ ^ (∑ i, a.toAdd i * b.toAdd i).val)
      {s : ℕ},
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
    let side := ⌊(M:ℝ)*(deg₀:ℝ)^(2*a₀)*R^C⌋₊
    let tol := (2:ℝ)^(-3*precision a₀ M deg₀*R^power)
    ∀ (places : Finset (Ideal (𝓞 K)))
    (shift : ↥places → Equiv.Perm G)
    (poly : ↥places → BoundedFrequency d M → G → (Fin d → ℕ) → MvPolynomial V K)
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
    {total r₂ : ℕ} (T : ℝ) (hr : 0 < r₂) (hsel : total = b*full.card)
    (hn : j*(3*2^j) ≤ A) (hrT : (r₂:ℝ) ≤ 2*Real.exp T)
    (hT : Real.exp T ≤ (deg₀:ℝ)^(((1/2:ℝ)/4)*(full.card:ℝ)))
    (hx : 0 < Fintype.card X) (hx₀ : Fintype.card X ≤ 2^(A/2)),
    let π := fun v => productPerm d J₀ (shift v)
    let op := fun v u => waveShear (π v) (productJet J₀ (poly v u))
    let active := uniformActive (N^total) r₂ V₀
    let expand : Ξ → List (SingleAlphabet (Fin j × β) d M) := rawExpansion (m:=M) idx pick t₀
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let repl := fun v u => eraseRows (mask v u) (op v u) * (waveShear (π v) corr).map
      (MvPolynomial.C : K →+* MvPolynomial V K) + (lift v u).map MvPolynomial.C
    let letters := fun v => modelReplacement P₀ full M J J₀ (fun _ => repl v) w χ ζ q
    let polyL := fun v l => ((expand l).map (letters v)).prod
    let loss := ⌊(Fintype.card X:ℝ)/R^30⌋₊
    r₂*V₀^1000 ≤ N^total →
    Fintype.card X = N^total * Fintype.card Y →
    active*r₂*Fintype.card Y ≤ 2^A →
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 →
    (∀ (v₀ : ↥places) (node : V → Fin size) (g₀ : (K ≃ₐ[Base] K)),
      let y := streamDirectionSmallNode emb hL₀ node
      let M₁ := manyBoxBasis h U (fun s => U * manyNodeMatrix ℂ y s)
      ∃ (Wmax : ℝ) (L H bits : ℕ)
        (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
        (Ω : Set (Fin d → ℝ)) (η : ℝ) (σ : Type) (chartMap : (Fin d → ℂ) → σ → ℂ),
      Wmax ≤ 2^(precision a₀ M (deg₀)*R^(10*z₀)) ∧
      (
      let t₀ := Fintype.card (Fin j × β)
      let mass := (2*(M:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ R ∧ 4*⌈R⌉₊^3*t₀ ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin j × β × Fin d) → 4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ M^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^bits*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^bits)^(t₀-1) ≤ (2:ℝ)^(-3*(precision a₀ M (deg₀))*R^power))) ∧
      L ≤ M ^ 2 ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      (∀ y ∉ chart, keep y) ∧
      (∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) ∧
      (let y := fun i => ((node i).val : K)
       let perm := (curveBoxTransport (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) 1 chartMap) ∧
      ∀ u, ∃ p : MvPolynomial σ K,
        retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) p chartMap) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          (ψ g₀) (MvPolynomial.eval y (poly v₀ u (shift v₀ a) i)) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial ((ψ g₀)) p chartMap)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) ) →
    ∀ {r₁ : ℕ}, r₁ + (waveIndices x).card * (j * (3 * 2^j) * (j*loss)) ≤ Fintype.card X/(2*A^500) →
    ∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[Base] ℂ),
    OrbitFiber (m₂:=M) (fun l => (streamLetters places polyL v l).map (MvPolynomial.eval (fun i => ((node i).val : K))))
      φ.toRingHom (fun t l => (t,l)) Y (Fin active) (Fin r₂) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision a₀ M deg₀*R^(3*(10*z₀)+1)))
      ((2:ℝ)^(precision a₀ M deg₀*R^(2*(10*z₀+1)+1))) (tol+tol) := by
  have hd : 0 < d := (Nat.zero_le _).trans_lt (h.symm (none,0,0)).isLt
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  run_tac IO.eprintln "stage obtain ⟨E,mode"
  refine (manyPairNodeModel (I:=I₀) (J:=J₁) h hr hb c b₀ hs hp p U hf anchor).elim fun E model => ?_
  run_tac IO.eprintln "stage filter_upwards"
  refine (model.and (streamNodeOrbitFiberVary (curveBoxScales hb' hs) r d (by omega)
    C z₀ (1/(b:ℝ)) hz (by positivity) hd E power hpw)).mono fun t both => ?_
  have ready := both.1
  have run := both.2
  run_tac IO.eprintln "stage intro F m N D "
  intro F m N D hD a ha lt y hy hz' near
  run_tac IO.eprintln "stage intro _ _ hq h"
  intro _ _ hq hl W hc graph K Base _ _ _ _ _ _ _ _ _ τ hτ ρ enum size emb hL₀ hsize
  run_tac IO.eprintln "stage intro S₀ deg₀ "
  intro S₀ deg₀ a₀ M j' b' G' ψ w V R A x J β k J₀ _ τ₀ ζ hζ h₀ χ₀ hχ s
  run_tac IO.eprintln "stage intro r₀ P₀ χ "
  intro r₀ P₀ χ q' P₁ W₀ W' full X' Ξ Y V₀ side tol places shift poly slot idx pick
  run_tac IO.eprintln "stage intro c' delet"
  intro c' deleted hR corr except lift hbad ht hl' hd' hc' hstage t₀
  run_tac IO.eprintln "stage intro total r₂"
  intro total r₂ T hr' hsel hn hrT hT hx hx₀ π op a' expand mask repl letters polyL loss
  run_tac IO.eprintln "stage intro hsmall h"
  intro hsmall hcard hsize' hscale jets
  run_tac IO.eprintln "stage refine run (K:"
  refine run (K:=K) (Γ:=K ≃ₐ[Base] K) (I:=S) (s:=s) (c:=c') (deleted:=deleted) (total:=total) (r:=r₂) (L₀:=Base) (V:=V) (size:=size) h ρ S₀ τ₀ ζ hζ h₀ χ₀ hχ ψ
    places shift poly w slot idx pick hR corr except lift hbad ht hl' hd' hc' hstage t₀
    T hr' hsel hn hrT hT hx hx₀ hsmall hcard hsize' hscale (fun _ _ _ => True)
    ?_
  run_tac IO.eprintln "stage exact (ready ("
  exact (ready (K:=K) (Base:=Base) (D:=D) (size:=size) hD a ha lt y hy hz' near hq hl W hc graph τ hτ ρ enum (J₀:=J₀) (side:=side)
      (β₀:=β) (z₀:=z₀) (power:=power) (R:=R) emb hL₀ hsize places shift poly jets)

#print axioms manyPairNodeFiber
end Q484.JointCrystal

