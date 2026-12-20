import Q484.JointCrystal.ManyPairSymbolicOrbit
import Q484.SingleCrystal.DyadicStreamNodeOrbit
import Q484.SingleCrystal.StreamDirectionBox
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
open Q484.Scales Filter

open Q484.Tensor Q484.Criterion Q484.CompareFull Q484.HeightGrid Q484.Crystal Q484.Smooth Q484.NodeVary Q484.Upper Q484.Compression Q484.Local Q484.Corners Q484.TraceNext

theorem manyPairSymbolicFiber {S : Type} [Fintype S] [DecidableEq S] {d k : ℕ}
    {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (hk : 2 ≤ k)
    {α power : ℝ} (ha₀ : 0 < α) (hp : 0 ≤ power) (d₀ b e : ℕ) (hd₀ : k+75 ≤ d₀)
    (C z : ℝ) (hz : ((d₀+10:ℕ):ℝ) ≤ 10*z)
    (hC : ((d₀+6:ℕ):ℝ)+1+power+(k:ℝ)+70+((b:ℝ)+1)+1+20 ≤ C) :
    ∀ᶠ r in atTop,
    let R := smoothR (seq r)
    let prec := precision α (seq r) (deg r)
    let P₀ := prec
    let M₀ := ⌈P₀ * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let degree := ((1+1) * (1+1+2) + 2) * (M₀+1)
    let bound := Real.exp (((↑(1+1:ℕ):ℝ) * (3 + Real.log 1) + 2) * M₀) * Real.exp (0 * P₀) + 2
    let H := ⌈P₀ * R ^ ((d₀+6:ℕ):ℝ)⌉₊
    let s := ((d₀+6:ℕ):ℝ) + 1
    let bits := ⌈prec * R ^ (s + power + (k : ℝ) + 70)⌉₊
    let cut := ⌈prec * R ^ (s + power + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
    let radius := (R ^ ((b : ℝ) + 1))⁻¹
    let J := seq r * ⌈R⌉₊ ^ (k+65)
    let N := seq r ^ k
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N],
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d N y)
    ∀ {I J₁ L F : Type} [Field L] [CharZero L] [Field F] [Algebra L F]
    (h : Fin d ≃ Q484.CrystalFull.Letter S) (lift : S × Fin 5 ↪ MarkParam I J₁)
    (A : Q484.CrystalFull.Frame ℂ) (ha : A.det ≠ 0)
    (τ : F →+* ℂ) (g₂ : Option S × Fin 2 → L)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (ρ : CoordinateAut (Q484.CrystalFull.Letter S) N),
    let π := (curveBoxTransport (manyNodeBoxMatrix N h ρ).val (manyNodeBoxMatrix N h ρ).isUnit).toEquiv
    ∀ (ok : (Fin d → ZMod (seq r ^ k)) → Prop) (V : (Fin d → ZMod (seq r ^ k)) → Values (F:=F) (fun _ : Option S × Fin 2 => Empty))
    {Ω : Set (Fin d → ℝ)} {η : ℝ} (hη : 0 < η) (hr : radius ≤ η)
    (hbox : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ)
    (hb : generatorBalls ((manyPairForms h A (fun _ => A)).manyChart E) Ω η radius ((2 : ℝ)^⌈R^2⌉₊))
    (hv : ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π y)) Ωᶜ →
      GridManyValues τ (V y) (manyPairForms h A (fun _ => A)) E (fun j => (grid (π y) j : ℂ)))
    (q : BoundedFrequency d (seq r) → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
    {D size : ℕ} (hL : size ≤ D+1) (node : MarkParam I J₁ → Fin size)
    (hd : ∀ u, (q u).totalDegree ≤ degree)
    (hc : ∀ u (ψ : L →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ bound),
    let labels := fun _ : Option S × Fin 2 => Empty
    let y := streamDirectionSmallNode lift hL node
    let M := manyBoxBasis h A (fun s => A * manyNodeMatrix ℂ y s)
    ∀ (shift : Equiv.Perm G) (bad except : Finset (Fin d → ZMod N)),
    (bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N)) →
    (except.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N)) →
    (∀ y ∉ except, ok y) →
    (∀ y ∉ bad, 3 * η ≤ Metric.infDist (grid y) Ωᶜ) →
    (∀ j t, ‖symbolDirections M j t‖ ≤ (seq r:ℝ)^e) →
    let poly := fun u (a : G) => manyPairSymbolicJet (denom labels) (manyPairSymbolicW h lift F g₂)
      q (point (ok (shift.symm a).toAdd) (V (shift.symm a).toAdd)) u
    let side := ⌊(seq r:ℝ)*(deg r:ℝ)^(2*α)*R^C⌋₊
    let β := Fin ⌈Q484.Scales.X (seq r)^3⌉₊
      ∃ (Wmax : ℝ) (L H bits : ℕ)
        (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
        (Ω : Set (Fin d → ℝ)) (η : ℝ) (σ : Type) (chartMap : (Fin d → ℂ) → σ → ℂ),
      Wmax ≤ 2^(prec*R^(10*z)) ∧
      (
      let t₀ := Fintype.card (Fin k × β)
      let mass := (2*(seq r:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ R ∧ 4*⌈R⌉₊^3*t₀ ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin k × β × Fin d) → 4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ seq r^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^bits*(mass*(1+fourierRowBound (symbolDirections M)*L)^J+
          (1/2:ℝ)^bits)^(t₀-1) ≤ (2:ℝ)^(-3*(prec)*R^power))) ∧
      L ≤ seq r ^ 2 ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      (∀ y ∉ chart, keep y) ∧
      (∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) ∧
      (let y := fun i => ((node i).val : F)
       let perm := π
      retainedJets Ω η L H bits J (symbolDirections M) (conjugatePolynomial τ 1 chartMap) ∧
      ∀ u, ∃ p : MvPolynomial σ F,
        retainedJets Ω η L H bits J (symbolDirections M) (conjugatePolynomial τ p chartMap) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
          τ (MvPolynomial.eval y (poly u (shift a) i)) =
            holoMultiDeriv (symbolDirections M) i (conjugatePolynomial τ p chartMap)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) := by
  filter_upwards [manyPairSymbolicOrbit (S:=S) (d:=d) scale hk ha₀ hp d₀ b e hd₀ C z hz hC] with r run
  intro R prec P₀ M₀ degree bound H s bits cut radius J N G _ grid I J₁ L F _ _ _ _ h lift A ha τ g₂ E h₂ ρ π
  intro ok V Ω η hη hr hbox hb hv q D size hL node hd hc labels y M shift bad except hbad hex hkeep hpoint hv₁ poly side β
  exact run h lift A ha τ g₂ E h₂ grid π ok V hη hr hbox hb hv q (fun i => (node i).val) hd hc
    shift bad except hbad hex hkeep hpoint hv₁

#print axioms manyPairSymbolicFiber
end Q484.JointCrystal

