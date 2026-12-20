import Q484.SingleCrystal.ManyPairAtlasFiber
import Q484.JointCrystal.ManyPairTaylorOrbit
open Filter Q484.Division
open Q484.CrystalFull Q484.Crystal Q484.Height
attribute [local instance] weierstrassAction
open Q484.PositiveSection Q484.ChartPhysical Q484.Scales Q484.CompareFull Q484.MovingCompare Q484.QuantTheta
namespace Q484.JointCrystal
open Q484.Height.ComplexFactor
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.General Q484.Stopping Q484.Corners Q484.Upper Q484.Quant Q484.Mixed Q484.Smooth Q484.Arch
open scoped Classical NumberField
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 40000
open Q484.Tensor Q484.Criterion Q484.HeightGrid Q484.NodeVary Q484.Local Q484.TraceNext
open Q484.SingleCrystal Q484.Readout Q484.Compression Q484.Signed Matrix Module
set_option exponentiation.threshold 1100
theorem manyPairTaylorFiber {S I₀ J₁ : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {r b d l : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S) {e : Words S r} {v : Words S r → ℂ}
    {G : Set (Words S r → ℤ)} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ}
    (hr : 0 < r) (hb : 100*(d^(2*r))*(2*r) ≤ b) (c : Words S r → ℚ) (b₀ : ℕ)
    (hs : ∀ᶠ t in atTop, DenseSelectedAt e v G (2*r) l b (d^(2*r)) t (j t) (q t) (pool t))
    (hp : ∀ᶠ t in atTop, pool t = Q484.Main.primeWindowSet (window b t (j t)))
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (U : Q484.CrystalFull.Frame ℂ) (hf : U.det ≠ 0) (anchor : S → Fin 5 → ℕ) (C z₀ power : ℝ) (hz : 2*(((↑(2*r:ℕ)):ℝ)+65) ≤ z₀) (hpw : 0 ≤ power)
    (c₀ width : ℕ) (hd₀ : 2*r+75 ≤ (c₀+2)) (hw : 154 ≤ width)
    (hz' : ((c₀+2+10:ℕ):ℝ) ≤ 10*z₀)
    (hC : ((c₀+2+6:ℕ):ℝ)+1+power+((2*r:ℕ):ℝ)+70+((width:ℝ)+1)+1+20 ≤ C)
    (emb : S × Fin 5 ↪ MarkParam I₀ J₁)
    {L Ω : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω]
    {curve : Option S → WeierstrassCurve.Affine L} (betti : ∀ i, CurveBetti (curve i) Ω)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (periods : Option S × Fin 2 → FW.Periods)
    (Λ η : Option S × Fin 2 → ℤ × ℤ →+ ℂ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim U (fun _ => U))⁻¹ 0 r =
      Λ i (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim U (fun _ => U))⁻¹ 1 r =
      η i (if r = 0 then (1,0) else (0,1)))
    (sigma : ∀ i, SigmaPeriods (E i).S (Λ i) (η i))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (g₂ : Option S × Fin 2 → L) (A₁ B₁ : Option S → Polynomial L) (u₁ : L) :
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
    (K : IntermediateField L Ω) [NumberField K] [IsScalarTower ℚ L K] [DecidableEq K]
    [FiniteDimensional L K] [IsGalois L K] [Fintype (K ≃ₐ[L] K)]
    (ρ : (K ≃ₐ[L] K) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (τ : K →ₐ[ℚ] ℂ) (h₂ : ∀ i, τ (algebraMap L K (g₂ i)) = (E i).g₂)
    (hτ : ∀ a : L, τ (algebraMap L K a) = algebraMap L ℂ a)
    (enum : Fin (d^(2*r)) ≃ Words S r)
    {size : ℕ} (hL₀ : size ≤ D+1) (hsize : size ≤ m^b₀),
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix (m^(2*r)) h (ρ g)).val (manyNodeBoxMatrix (m^(2*r)) h (ρ g)).isUnit).toEquiv
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d (m^(2*r)) y)
    ∀
    (pts : (Fin d → ZMod (m^(2*r))) → ManyNodePoints curve K (m^(2*r)))
    (hpts : ∀ y i j, WeierstrassCurve.Affine.Point.map (W' := curve i) (IsScalarTower.toAlgHom L K Ω)
      (pts y i j).val = (manyNodeDecode betti (m^(2*r)) (y ∘ h.symm) i j).val)
    (hact : ∀ g y i j, pts (π g y) i j = torsionTranslate (m^(2*r)) g (pts y i j))
    (B : (Fin d → ZMod (m^(2*r))) → Option S × Fin 2 → K)
    (hB : ∀ g, ∀ y, manyPairValid pts y → ∀ i, g (B y i) = B (π g y) i),
    (∀ y, manyPairValid pts y → GridManyValues τ.toRingHom (manyPairValues pts B y)
      (manyPairForms h U (fun _ => U)) E (fun j => (grid y j : ℂ))) →
      let S₀ := samplingSubgroup e (pool t) hq hl (fun l => pulledGraph (hc l) (graph l))
      let deg₀ := Q484.Scales.degree b t (j t)
      let a₀ := 1/(b:ℝ)
      let M := m
      let j := 2*r
      let b := d^j
      let G := Multiplicative (Fin d → ZMod N)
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
    (f : ↥places → BoundedFrequency d m → MvPolynomial ((Option S × Fin 2) × Fin 3) L),
    let prec := precision a₀ m deg₀
    let cost := prec * R ^ (c₀:ℝ)
    let H := ⌈prec * R ^ ((c₀:ℝ)+2)⌉₊
    ∀ (D₁ b₁ : ℕ), 0 < b₁ → (D₁:ℝ) ≤ cost → Real.log b₁ ≤ cost →
    (∀ v u, (f v u).totalDegree ≤ D₁) →
    (∀ v u, MvPolynomial.C (b₁:L) * f v u ∈ jetIntegral _ (integralClosure ℤ L).toSubring) →
    (∀ v u (ψ : L →+* ℂ), Real.log (max 1 (simplexMass (MvPolynomial.map ψ (f v u)))) ≤ cost) →
    let q₀ := fun v u => rename (manyPairJetRename S) (jetManyTransport Prod.fst A₁ B₁ (f v u) u₁ H)
    let labels := fun _ : Option S × Fin 2 => Empty
    let poly : ↥places → BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial V K := fun v u (a : G) => manyPairSymbolicJet (denom labels) (manyPairSymbolicW h emb K g₂)
      (q₀ v) (point (manyPairValid pts ((shift v).symm a).toAdd) (manyPairValues pts B ((shift v).symm a).toAdd)) u
    ∀ (slot : Fin s × Bool → Fin j ↪ Fin k)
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
    ∀ {r₁ : ℕ}, r₁ + (waveIndices x).card * (j * (3 * 2^j) * (j*loss)) ≤ Fintype.card X/(2*A^500) →
    ∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ),
    OrbitFiber (m₂:=M) (fun l => (streamLetters places polyL v l).map (MvPolynomial.eval (fun i => ((node i).val : K))))
      φ.toRingHom (fun t l => (t,l)) Y (Fin active) (Fin r₂) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision a₀ M deg₀*R^(3*(10*z₀)+1)))
      ((2:ℝ)^(precision a₀ M deg₀*R^(2*(10*z₀+1)+1))) (tol+tol) := by
  have hd : 0 < d := (Nat.zero_le _).trans_lt (h.symm (none,0,0)).isLt
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have scale := curveBoxScales hb' hs
  refine ((manyPairAtlasFiber (I₀:=I₀) (J₁:=J₁) h hr hb c b₀ hs hp p U hf anchor C z₀ power hz hpw
    (c₀+2) width hd₀ hw hz' hC emb betti E periods Λ η hΛ hη sigma period_eq zeros g₂).and
    ((manyPairTaylorOrbit (S:=S) Prod.fst A₁ B₁ u₁ scale (show 0 < 1/(b:ℝ) by positivity) (c₀+2)).and
      ((smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)))).mono fun t both => ?_
  intro F m N D hD a ha lt y hy hz'₀ near
  intro _ _ hq hl W hc graph K _ _ _ _ _ _ ρ τ h₂ hτ enum size hL₀ hsize π₀ grid pts hpts hact B hB hval
  intro S₀ deg₀ a₀ M j' b' G' w V R A x J β k J₀ _ τ₀ ζ hζ h₀ χ₀ hχ s
  intro r₀ P₀ χ q' P₁ W₀ W' full X' Ξ Y V₀ side tol places shift f prec cost H D₁ b₁ hb₁ hD₁ hlog hdeg hi hm q₀ labels poly slot idx pick
  intro c' deleted hR corr except lift hbad ht hl' hd' hc' hstage t₀
  intro total r₂ T hr' hsel hn hrT hT hx hx₀ π op active expand mask repl letters polyL loss
  intro hsmall hcard hsize' hscale
  let T₁ := prec * R ^ (((c₀+2:ℕ)):ℝ)
  have ht₁ : 1 ≤ T₁ := both.2.1.1
  have hr₁ : 1 ≤ R := both.2.2
  have hbnd : cost ≤ 2*T₁ := by
    have hprec : 0 ≤ prec := by unfold prec precision; positivity
    have he : cost ≤ T₁ := by
      apply mul_le_mul_of_nonneg_left _ hprec
      exact Real.rpow_le_rpow_of_exponent_le hr₁ (by push_cast; linarith)
    exact he.trans (by linarith)
  have hH : (H:ℝ) ≤ 2*T₁ := by
    change (⌈prec * R ^ ((c₀:ℝ)+2)⌉₊:ℝ) ≤ _
    have he : prec * R ^ ((c₀:ℝ)+2) = T₁ := by unfold T₁; simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [he]
    exact (Nat.ceil_lt_add_one (show 0 ≤ T₁ by linarith)).le.trans (by linarith)
  obtain ⟨den,_,_,run⟩ := both.2.1.2 D₁ H b₁ hb₁ (hD₁.trans hbnd) hH (hlog.trans hbnd)
  have result := fun v u => run (RingHom.id L) (f v u) (hdeg v u) (hi v u) (fun ψ => (hm v u ψ).trans hbnd)
  simp only [Polynomial.map_id, RingHom.id_apply] at result
  exact both.1 (s:=s) (c:=c') (deleted:=deleted) (total:=total) (r₂:=r₂)
    hD a ha lt y hy hz'₀ near hq hl W hc graph K ρ τ h₂ hτ enum hL₀ hsize pts hpts hact B hB hval
    τ₀ ζ hζ h₀ χ₀ hχ places shift q₀ (fun v u => (result v u).1) (fun v u => (result v u).2.2.2)
    slot idx pick hR corr except lift hbad ht hl' hd' hc' hstage t₀
    T hr' hsel hn hrT hT hx hx₀ hsmall hcard hsize' hscale

#print axioms manyPairTaylorFiber
end Q484.JointCrystal

