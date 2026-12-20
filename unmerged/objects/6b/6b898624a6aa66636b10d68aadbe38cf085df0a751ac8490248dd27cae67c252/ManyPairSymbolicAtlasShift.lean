import Q484.SingleCrystal.ManyPairSymbolicFiber
import Q484.SingleCrystal.StreamDirectionPower
import Q484.JointCrystal.ManyPairShiftGrid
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
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
open Q484.Tensor Q484.Criterion Q484.HeightGrid Q484.NodeVary Q484.Local Q484.TraceNext
theorem manyPairSymbolicAtlasShift {S I J₁ : Type} [Fintype S] [DecidableEq S] {d n : ℕ}
    {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (hn : 1 ≤ n)
    {α power : ℝ} (ha₀ : 0 < α) (hp : 0 ≤ power) (d₀ b b₀ : ℕ) (hd₀ : 2*n+75 ≤ d₀)
    (hb : 154 ≤ b) (C z : ℝ) (hz : ((d₀+10:ℕ):ℝ) ≤ 10*z)
    (hC : ((d₀+6:ℕ):ℝ)+1+power+((2*n:ℕ):ℝ)+70+((b:ℝ)+1)+1+20 ≤ C)
    (h : Fin d ≃ Q484.CrystalFull.Letter S) (lift : S × Fin 5 ↪ MarkParam I J₁)
    (A : Q484.CrystalFull.Frame ℂ) (ha : A.det ≠ 0)
    {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω]
    {W : Option S → WeierstrassCurve.Affine L} (betti : ∀ i, CurveBetti (W i) Ω)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (periods : Option S × Fin 2 → FW.Periods)
    (Λ η : Option S × Fin 2 → ℤ × ℤ →+ ℂ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim A (fun _ => A))⁻¹ 0 r =
      Λ i (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim A (fun _ => A))⁻¹ 1 r =
      η i (if r = 0 then (1,0) else (0,1)))
    (sigma : ∀ i, SigmaPeriods (E i).S (Λ i) (η i))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (g₂ : Option S × Fin 2 → L) :
    ∀ᶠ r in atTop,
    let R := smoothR (seq r)
    let prec := precision α (seq r) (deg r)
    let P₀ := prec
    let M₀ := ⌈P₀ * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let degree := ((1+1) * (1+1+2) + 2) * (M₀+1)
    let bound := Real.exp (((↑(1+1:ℕ):ℝ) * (3 + Real.log 1) + 2) * M₀) * Real.exp (0 * P₀) + 2
    let m := seq r
    let J := m * ⌈R⌉₊ ^ (2*n+65)
    let N := m^(2*n)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N]
    (F : IntermediateField L Ω) [NumberField F] [IsScalarTower ℚ L F] [DecidableEq F]
    [FiniteDimensional L F] [IsGalois L F] [Fintype (F ≃ₐ[L] F)]
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (τ : F →ₐ[ℚ] ℂ) (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂),
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix (m^(2*n)) h (ρ g)).val (manyNodeBoxMatrix (m^(2*n)) h (ρ g)).isUnit).toEquiv
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d (m^(2*n)) y)
    ∀
    (pts : (Fin d → ZMod (m^(2*n))) → ManyNodePoints W F (m^(2*n)))
    (hpts : ∀ y i j, WeierstrassCurve.Affine.Point.map (W' := W i) (IsScalarTower.toAlgHom L F Ω)
      (pts y i j).val = (manyNodeDecode betti (m^(2*n)) (y ∘ h.symm) i j).val)
    (hact : ∀ g y i j, pts (π g y) i j = torsionTranslate (m^(2*n)) g (pts y i j))
    (B : (Fin d → ZMod (m^(2*n))) → Option S × Fin 2 → F)
    (hB : ∀ g, ∀ y, manyPairValid pts y → ∀ i, g (B y i) = B (π g y) i),
    (∀ y, manyPairValid pts y → GridManyValues τ.toRingHom (manyPairValues pts B y)
      (manyPairForms h A (fun _ => A)) E (fun j => (grid y j : ℂ))) →
    ∀ {D size : ℕ} (hL : size ≤ D+1) (hsize : size ≤ m^b₀)
      (places : Finset (Ideal (𝓞 F))) (shift : ↥places → Equiv.Perm G)
      (mat : ↥places → (F ≃ₐ[L] F) → CoordinateAut (Q484.CrystalFull.Letter S) N)
      (hmat : ∀ v g (y : Fin d → ZMod N), (curveBoxTransport (manyNodeBoxMatrix N h (mat v g)).val
        (manyNodeBoxMatrix N h (mat v g)).isUnit).toEquiv y = π g (shift v (Multiplicative.ofAdd y)).toAdd)
      (q : ↥places → BoundedFrequency d m → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L),
    (∀ v u, (q v u).totalDegree ≤ degree) →
    (∀ v u (ψ : L →+* ℂ) j, ‖ψ ((q v u).coeff j)‖ ≤ bound) →
    let labels := fun _ : Option S × Fin 2 => Empty
    let poly := fun v u (a : G) => manyPairSymbolicJet (denom labels) (manyPairSymbolicW h lift F g₂)
      (q v) (point (manyPairValid pts a.toAdd) (manyPairValues pts B a.toAdd)) u
    let side := ⌊(m:ℝ)*(deg r:ℝ)^(2*α)*R^C⌋₊
    let β := Fin ⌈Q484.Scales.X m^3⌉₊
    ∀ (v : ↥places) (node : MarkParam I J₁ → Fin size) (g : F ≃ₐ[L] F),
    let y := streamDirectionSmallNode lift hL node
    let M := manyBoxBasis h A (fun s => A * manyNodeMatrix ℂ y s)
    let τ' := (orbitEmbedding τ g).toRingHom
      ∃ (Wmax : ℝ) (L H bits : ℕ)
        (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
        (Ω : Set (Fin d → ℝ)) (η : ℝ) (σ : Type) (chartMap : (Fin d → ℂ) → σ → ℂ),
      Wmax ≤ 2^(prec*R^(10*z)) ∧
      (
      let t₀ := Fintype.card (Fin (2*n) × β)
      let mass := (2*(seq r:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ R ∧ 4*⌈R⌉₊^3*t₀ ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin (2*n) × β × Fin d) → 4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ seq r^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^bits*(mass*(1+fourierRowBound (symbolDirections M)*L)^J+
          (1/2:ℝ)^bits)^(t₀-1) ≤ (2:ℝ)^(-3*(prec)*R^power))) ∧
      L ≤ seq r ^ 2 ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      (∀ y ∉ chart, keep y) ∧
      (∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) ∧
      (let y := fun i => ((node i).val : F)
       let perm := (curveBoxTransport (manyNodeBoxMatrix N h (mat v g)).val (manyNodeBoxMatrix N h (mat v g)).isUnit).toEquiv
      retainedJets Ω η L H bits J (symbolDirections M) (conjugatePolynomial τ' 1 chartMap) ∧
      ∀ u, ∃ p : MvPolynomial σ F,
        retainedJets Ω η L H bits J (symbolDirections M) (conjugatePolynomial τ' p chartMap) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
          τ' (MvPolynomial.eval y (poly v u (shift v a) i)) =
            holoMultiDeriv (symbolDirections M) i (conjugatePolynomial τ' p chartMap)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) := by
  filter_upwards [manyPairSymbolicFiber (S:=S) (d:=d) (k:=2*n) scale (by omega)
    ha₀ hp d₀ b (5*b₀+1) hd₀ C z hz hC, scale.m_top.eventually
      (manyPairBalls h A (fun _ => A) E periods Λ η hΛ hη sigma period_eq zeros hn hb),
    scale.m_top.eventually (manyPairChartEventually h hn),
    scale.m_top.eventually (streamDirectionPower (I:=I) (J:=J₁) h A ha b₀)] with r run balls hc arch
  intro R prec P₀ M₀ degree bound m J N G nz F _ _ _ _ _ _ ρ τ h₂ π grid pts hpts hact B hB hval
  intro D size hL hsize places shift mat hmat q hd hcoeff labels poly side β v node g
  have hkeep := manyPairChartKeep h N betti F pts hpts
  have all := manyPairGridAll pts B τ (manyPairForms h A (fun _ => A)) E π grid hact hB hval
  obtain ⟨bad,Ω',η',hp',hr,hbad,hpoint,hbox,hballs⟩ := balls
  obtain ⟨_,_,hM,_⟩ := arch lift hL node hsize
  have h₂' (i) : (orbitEmbedding τ g).toRingHom (algebraMap L F (g₂ i)) = (E i).g₂ := by
    change τ (g (algebraMap L F (g₂ i))) = _
    rw [g.commutes,h₂]
  let sh : Equiv.Perm (Fin d → ZMod N) :=
    { toFun := fun a => (shift v (Multiplicative.ofAdd a)).toAdd
      invFun := fun a => ((shift v).symm (Multiplicative.ofAdd a)).toAdd
      left_inv := fun a => congrArg Multiplicative.toAdd ((shift v).symm_apply_apply (Multiplicative.ofAdd a))
      right_inv := fun a => congrArg Multiplicative.toAdd ((shift v).apply_symm_apply (Multiplicative.ofAdd a)) }
  have hkeep' : ∀ a ∉ (manyPairChartSet h N).map sh.symm.toEmbedding, manyPairValid pts (sh a) := by
    intro a ha'
    apply hkeep
    intro he
    exact ha' (Finset.mem_map.mpr ⟨sh a,he,sh.symm_apply_apply a⟩)
  have hc' := hc
  have jets := run h lift A ha (orbitEmbedding τ g).toRingHom g₂ E h₂' (mat v g)
    (fun a => manyPairValid pts (sh a)) (fun a => manyPairValues pts B (sh a)) hp' hr hbox hballs
    (fun y hy _ => by rw [hmat]; exact all g (sh y) hy)
    (q v) hL node (hd v) (hcoeff v) (shift v) bad ((manyPairChartSet h N).map sh.symm.toEmbedding)
    hbad (by rw [Finset.card_map]; exact hc') hkeep' hpoint
  have heq (a : G) : sh ((shift v).symm a).toAdd = a.toAdd :=
    congrArg Multiplicative.toAdd ((shift v).apply_symm_apply a)
  simp only [heq] at jets
  refine jets ?_
  intro i j
  unfold symbolDirections
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) (by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Complex.norm_ofNat]
    linarith [Real.pi_gt_three])).trans (hM i j)

#print axioms manyPairSymbolicAtlasShift
end Q484.JointCrystal

