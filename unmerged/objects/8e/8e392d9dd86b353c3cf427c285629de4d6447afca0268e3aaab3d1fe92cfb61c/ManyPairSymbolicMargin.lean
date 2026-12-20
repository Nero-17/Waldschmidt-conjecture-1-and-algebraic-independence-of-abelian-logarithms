import Q484.JointCrystal.MovingBoxMargin
import Q484.JointCrystal.ManyPairSymbolicRetained
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
open Q484.Scales Filter

theorem manyPairSymbolicMargin {S : Type} [Fintype S] [DecidableEq S] {d k : ℕ}
    {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (hk : 2 ≤ k)
    {α power : ℝ} (ha₀ : 0 ≤ α) (hp : 0 ≤ power) (d₀ b e : ℕ) :
    ∀ᶠ r in atTop,
    let R := smoothR (seq r)
    let prec := precision α (seq r) (deg r)
    let P₀ := precision 0 (seq r) (deg r)
    let M₀ := ⌈P₀ * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let degree := ((1+1) * (1+1+2) + 2) * (M₀+1)
    let bound := Real.exp (((↑(1+1:ℕ):ℝ) * (3 + Real.log 1) + 2) * M₀) * Real.exp (0 * P₀) + 2
    let H := ⌈P₀ * R ^ ((d₀+6:ℕ):ℝ)⌉₊
    let s := ((d₀+6:ℕ):ℝ) + 1
    let bits := ⌈prec * R ^ (s + power + (k : ℝ) + 70)⌉₊
    let cut := ⌈prec * R ^ (s + power + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
    let radius := (R ^ ((b : ℝ) + 1))⁻¹
    let J := seq r * ⌈R⌉₊ ^ (k+65)
    ∀ {T G U L F : Type} [Field L] [CharZero L] [Field F] [Algebra L F]
    (h : Fin d ≃ Q484.CrystalFull.Letter S) (lift : S × Fin 5 → T)
    (A : Q484.CrystalFull.Frame ℂ) (ha : A.det ≠ 0)
    (τ : F →+* ℂ) (g₂ : Option S × Fin 2 → L)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (grid : G → Fin d → ℝ) (π : Equiv.Perm G)
    (ok : G → Prop) (V : G → Values (F:=F) (fun _ : Option S × Fin 2 => Empty))
    {Ω : Set (Fin d → ℝ)} {η : ℝ} (hη : 0 < η) (hr : radius ≤ η)
    (hbox : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ)
    (hb : generatorBalls ((manyPairForms h A (fun _ => A)).manyChart E) Ω η radius ((2 : ℝ)^⌈R^2⌉₊))
    (hv : ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π y)) Ωᶜ →
      GridManyValues τ (V y) (manyPairForms h A (fun _ => A)) E (fun j => (grid (π y) j : ℂ)))
    (q : U → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
    (node : T → ℕ)
    (hd : ∀ u, (q u).totalDegree ≤ degree)
    (hc : ∀ u (ψ : L →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ bound),
    let labels := fun _ : Option S × Fin 2 => Empty
    let M := manyBoxBasis h A (fun s => A * Q484.Crystal.fiveShears (fun j => (node (lift (s,j)) : ℂ)))
    let chart := (manyPairForms h A (fun _ => A)).manyChart E
    (∀ j t, ‖symbolDirections M j t‖ ≤ (seq r:ℝ)^e) →
    cut ≤ seq r ^ 2 ∧
    retainedJets Ω η cut H bits J (symbolDirections M) (conjugatePolynomial τ 1 chart) ∧
    ∀ u, ∃ p : MvPolynomial (Unit × P labels) F,
      retainedJets Ω η cut H bits J (symbolDirections M) (conjugatePolynomial τ p chart) ∧
      ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π y)) Ωᶜ → ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J →
      τ (eval (fun t => (node t : F)) (manyPairSymbolicJet (denom labels) (manyPairSymbolicW h lift F g₂)
        q (point (ok y) (V y)) u k)) =
        holoMultiDeriv (symbolDirections M) k (conjugatePolynomial τ p chart)
          (fun j => (grid (π y) j : ℂ)) / ∏ j, ((k j).factorial : ℂ) := by
  filter_upwards [orbit_jet_envelope_margin_moving scale hk ha₀ hp 1 1 1 d₀ k b 1 0 d e
    (Unit × P (fun _ : Option S × Fin 2 => Empty))] with r run
  intro R prec P₀ M₀ degree bound H s bits cut radius J T G U L F _ _ _ _ h lift A ha τ g₂ E h₂
  intro grid π ok V Ω η hη hr hbox hb hv q node hd hc labels M chart hv₁
  obtain ⟨_,_,_,hcut,retained⟩ := run (symbolDirections M) hv₁ η Ω chart hη hr hbox hb
  have hrad : 0 ≤ radius := by
    have := smoothR_pos (seq r)
    unfold radius R
    positivity
  have hb₁ : 1 ≤ bound := by
    have hpos : 0 < Real.exp (((↑(1+1:ℕ):ℝ) * (3 + Real.log 1) + 2) * M₀) * Real.exp (0 * P₀) := by positivity
    unfold bound
    linarith
  refine ⟨hcut,manyPairSymbolicRetained h lift A ha τ g₂ E h₂ grid π ok V hη hrad hb hv q node
    cut H bits J degree bound hb₁ hd hc ?_⟩
  intro p hdeg hcoeff
  apply retained p τ 0 J (0 * P₀) le_rfl le_rfl hdeg
  simpa only [pow_zero,div_one] using hcoeff

#print axioms manyPairSymbolicMargin
end Q484.JointCrystal
