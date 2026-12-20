import Q484.JointCrystal.PairRealMoveN7
import Q484.JointCrystal.ManyNodeOrdered
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.Smooth Q484.Arch Q484.Mixed Q484.Corners Q484.Upper Q484.Quant Q484.Crystal Q484.General Q484.Stopping
open scoped Classical
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

open Q484.CompareFull


open Q484.Compression Q484.Main Q484.Readout Q484.MovingCompare Matrix
open scoped Fin.CommRing
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
open Q484.Geometry Q484.AddSection Q484.AddGraph WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra

open Q484.CrystalFull
theorem pairRealActionN7 {S L Ω₀ : Type} [Fintype S] [DecidableEq S]
    [Field L] [NumberField L] [Field Ω₀] [Algebra L Ω₀] [DecidableEq Ω₀]
    [Algebra Ω₀ ℂ] [IsGalois L Ω₀] (F : IntermediateField L Ω₀) [IsGalois L F]
    [NumberField F] [IsScalarTower ℚ L F]
    [DecidableEq F] [Algebra F ℂ] {d N m₀ J₀ r k : ℕ} [NeZero N]
    {W : Option S → WeierstrassCurve.Affine L}
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (τ : F →ₐ[ℚ] ℂ) (g₂ : Option S × Fin 2 → L)
    (a : Fin d → Frame (fun _ : Option S × Fin 2 => Empty) L)
    (forms : FrameForms (fun _ : Option S × Fin 2 => Empty) d)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (M : Matrix (Fin d) (Fin d) ℂ)
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (hx : ∀ l, forms.x (symbolDirections M l) = τ (algebraMap L F (a l).scalar))
    (hz : ∀ i l, forms.z i (symbolDirections M l) = τ (algebraMap L F ((a l).z i)))
    (ht : ∀ i l, forms.t i (symbolDirections M l) = τ (algebraMap L F ((a l).t i)))
    (betti : ∀ i, CurveBetti (W i) Ω₀)
    (fixed : ∀ g : Ω₀ ≃ₐ[L] Ω₀, g.restrictNormal F = 1 →
      ∀ i, ∀ x : killedBy N ((W i).baseChange Ω₀).Point, g • x.val = x.val)
    (model : Option S → ManyNodeVectorModel L)
    (β : ∀ i, killedBy N ((model i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : ∀ i, (model i).A.pointsOver F →+ Point ((W i).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (lift : ∀ i, killedBy N ((W i).baseChange F).Point → killedBy N ((model i).A.pointsOver F))
    (hlift : ∀ i t, φ i (lift i t).val = t.val)
    (he : ∀ i (g : F ≃ₐ[L] F) y, φ i (g • y) = Point.map (W' := W i) g.toAlgHom (φ i y)) :
    ∃ ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N,
    (∀ g : Ω₀ ≃ₐ[L] Ω₀, ρ (g.restrictNormal F) = manyNodeLetterAct betti N (NeZero.ne N) g) ∧
    ∃ pts : (Fin d → ZMod N) → ManyNodePoints W F N,
    (∀ y i j, Point.map (W' := W i) (IsScalarTower.toAlgHom L F Ω₀) (pts y i j).val =
      (manyNodeDecode betti N (y ∘ h.symm) i j).val) ∧
    let B := manyPairVectorFamily model W β lift pts
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix N h (ρ g)).val
      (manyNodeBoxMatrix N h (ρ g)).isUnit).toEquiv
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d N y)
    ∀ (hτ : τ.toRingHom = algebraMap F ℂ)
      (uniform : ∀ i : Option S × Fin 2, ℂ →+ (((W i.1).baseChange F).baseChange ℂ).Point)
      (aff : ∀ i t, (E i).S t ≠ 0 → ∃ h, uniform i t = Point.some ((E i).X t) ((E i).Y t / 2) h)
      (zeroes : ∀ i z, (E i).S z = 0 ↔ uniform i z = 0)
      (hgridX : ∀ y, manyPairValid pts y → forms.x (fun j => (grid y j : ℂ)) = 0)
      (hgridB : ∀ y, manyPairValid pts y → ∀ i, algebraMap F ℂ (B y i) =
        forms.t i (fun j => (grid y j : ℂ)) - (E i).ζ (forms.z i (fun j => (grid y j : ℂ))))
      (hgridU : ∀ y, manyPairValid pts y → ∀ i, uniform i (forms.z i (fun j => (grid y j : ℂ))) =
        complexPointEmbedding (W i.1) F (pts y i.1 i.2).val)
      (q : BoundedFrequency d m₀ → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
      (level m J cut : ℕ) (P₀₀ P' : ℝ) (ζ : F) (hζ : ζ ^ N = 1)
      (h₀ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
      (S₀ : AddSubgroup ((Fin (2*r) → Q484.CrystalFull.Letter S) → ZMod N))
      (e : Fin k ≃ Fin (2*r) × (Fin ⌈Q484.Scales.X level ^ 3⌉₊) × Fin d),
      let ψ := fun g : F ≃ₐ[L] F => (orbitEmbedding τ g).toRingHom
      let coeff := fun (u : BoundedFrequency d m₀) (y : Multiplicative (Fin d → ZMod N)) =>
        jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty))
          (fun i => frameManyW g₂ (fun _ => Empty.elim) (a i)) q
          (point (manyPairValid pts y.toAdd) (manyPairValues pts B y.toAdd)) u
      let U := fun u => productJet J₀ (coeff u)
    ∃ χ₀ : Multiplicative (Fin d → ZMod N) → Multiplicative (Fin d → ZMod N) →* Fˣ,
    Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    (∀ y z, (χ₀ y z : F) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val) ∧
    ∃ w : ↥(allSelections (Fin (2*r)) ((Fin ⌈Q484.Scales.X level ^ 3⌉₊) × Fin d)) → ↥((fullSelectionIndices (Fin (2*r)) ((Fin ⌈Q484.Scales.X level ^ 3⌉₊) × Fin d))ᶜ) ⊕ ((Fin (2*r)) → (Fin ⌈Q484.Scales.X level ^ 3⌉₊)) → F,
    (∀ τ : F →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin (2*r)) ((Fin ⌈Q484.Scales.X level ^ 3⌉₊) × Fin d))
      (fullDirectionMatrix (Fin ⌈Q484.Scales.X level ^ 3⌉₊) (pureCoordinates (2*r) (manyDirection S ℂ ∘ h))) c j) ∧
    (∀ i j, ((1 : ℕ) : F) * w i j ∈ (integralClosure ℤ F).toSubring) ∧
    (∀ ψ : F →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h)).toAddMonoidHom
    let P₀ := allowedLabels (Fin ⌈Q484.Scales.X level ^ 3⌉₊) (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin (2*r)) × (Fin ⌈Q484.Scales.X level ^ 3⌉₊) => χ₀
    let Q₀ := fun _ : (Fin (2*r)) × (Fin ⌈Q484.Scales.X level ^ 3⌉₊) => fun x : (Multiplicative (Fin d → ZMod N)) => x.toAdd
    let A := letterBlocks P₀ (collapsedFull ↥((fullSelectionIndices (Fin (2*r)) ((Fin ⌈Q484.Scales.X level ^ 3⌉₊) × Fin d))ᶜ) (Fin (2*r) → Fin ⌈Q484.Scales.X level ^ 3⌉₊)) m J J₀ (pairWindowLetterN7 e) pairWindowSignN7 (pairWindowBlocksN7 e U) w χ ζ Q₀
    let M₀ := fun _ : Fin (2*r) => M
    let direction := pureCoordinates (2*r) (manyDirection S ℂ ∘ h)
    let R := ⌈gridY level⌉₊
    let tol := (2:ℝ)^(-3*P₀₀)
    ∀ g₀ : (F ≃ₐ[L] F),
    let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter S) (2*r) (ρ g₀)).toAddEquiv.toAddMonoidHom
    ∃ κ : (ZMod N)ˣ, ψ g₀ ζ = ZMod.stdAddChar κ.val ∧
    ψ g₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val ∧
    ∃ p : Subtype P₀ ≃ Subtype (allowedLabels (Fin ⌈Q484.Scales.X level ^ 3⌉₊) (Sg.map e₀ : Set _)),
      (∀ l, (p l).val = globalRelabel κ ((manyNodeBoxMatrix N h (ρ g₀)).val) l.val) ∧
    ∀ (bad b₀ : ℕ) (uMax A₀ T₀ : ℝ),
    bad * R ^ 8 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) →
    0 < d → 2 ≤ 2*r → 2 ≤ gridY level → 0 < cut →
    cut ≤ level * ⌈smoothR level⌉₊^b₀ → ⌈smoothR level⌉₊^(b₀+40) ≤ level →
    (16:ℝ) * ((d * (2*r) * ⌈Q484.Scales.X level ^ 3⌉₊ : ℕ) : ℝ) ≤ smoothR level →
    level^(2*r) ≤ N →
    (Fintype.card (Fin (2*r) × Fin ⌈Q484.Scales.X level ^ 3⌉₊) : ℝ) * uMax ≤ P' * Real.log 2 →
    0 ≤ uMax → 0 ≤ P₀₀ → 2 ≤ smoothR level → 0 ≤ A₀ → A₀+3 ≤ T₀ →
    (Fintype.card (Fin (2*r) × Fin ⌈Q484.Scales.X level ^ 3⌉₊) : ℝ) * (uMax+2) ≤ P₀₀ * smoothR level ^ A₀ →
    ∀ (Ω : Set (Fin d → ℝ)) (margin C : ℝ) (m₁ H b : ℕ),
    let x := fun y : Multiplicative (Fin d → ZMod N) => torsionEquiv d N (π g₀ y.toAdd)
    let v := symbolDirections M
    0 ≤ C → (∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ C) → cut ≤ m₁^2 →
      (Finset.univ.filter (fun y : Fin d → ZMod N => ¬ manyPairValid pts y)).card +
        (Finset.univ.filter (fun z : Fin d → Fin N =>
          Metric.infDist (Q484.FourierCut.gridPoint z) Ωᶜ < 3 * margin)).card ≤ bad →
    ∀ (D : ℕ) (rad δ bound : ℝ),
      (∀ u, (q u).totalDegree ≤ D) →
      1 ≤ bound → generatorBalls (forms.manyChart E) Ω margin rad bound →
      (∀ u, (∑ j ∈ (q u).support,
        ‖τ (algebraMap L F ((q u).coeff j))‖) * bound ^ D ≤ (2 : ℝ)^H) →
      0 < margin → 0 < rad → 0 < δ →
      (∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) →
      0 < cut → 1 ≤ C → 8 * ((b : ℝ) / rad + 2 * b / margin) ≤ cut →
      (2 : ℝ)^H * (C * (2 * cut))^J₀ * (4 * (cut : ℝ) + 1)^d ≤ 2^b →
      J₀ + d < b → 2 * Real.pi ≤ C →
      (∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ C) →
    (d:ℝ) * Real.log (2 * (m₁:ℝ)^2 + 1) + H * Real.log 2 +
      J₀ * Real.log (1 + C * (m₁:ℝ)^2) ≤ uMax →
    ⌈P₀₀ * smoothR level ^ T₀⌉₊ ≤ b →
    BoxFiber (m := m) (J := J) (J₀ := J₀) («G» := (Multiplicative (Fin d → ZMod N))) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h) Sg pairWindowSignN7 P₀ (ψ g₀) A (fun l => boundedLetter m₀ l.2) M₀ direction ⌈(cut:ℝ)*smoothR level^40⌉₊ R tol ((2:ℝ)^P') := by
  obtain ⟨ρ,hρ⟩ := manyNodeLetter_descend betti N F fixed
  refine ⟨ρ,hρ,?_⟩
  refine pairRealMoveN7 (W := W) (J₀ := J₀) (m₀ := m₀) (r := r) (k := k)
    F h ρ τ g₂ a forms E M h₂ hx hz ht betti ?_ model β φ inj lift hlift he
  intro g x i t
  rw [hρ, manyNodeDecode_act]

#print axioms pairRealActionN7
end Q484.JointCrystal
