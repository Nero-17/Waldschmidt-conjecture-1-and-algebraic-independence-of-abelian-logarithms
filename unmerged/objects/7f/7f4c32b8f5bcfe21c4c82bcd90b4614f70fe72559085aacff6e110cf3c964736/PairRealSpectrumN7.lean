import Q484.JointCrystal.PairRealFixedErrorN7
import Q484.JointCrystal.PairRealFamilyN7
import Q484.JointCrystal.PairRealRetainedN7
import Q484.JointCrystal.PairRealScaleN7
import Q484.JointCrystal.PairRealCharacterN7
import Q484.JointCrystal.PairRealDyadicN7
import Q484.JointCrystal.PairRealGoodN7
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Filter Topology Q484.Local Q484.Spectral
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
theorem pairRealSpectrumN7 {S L F : Type} [Fintype S] [DecidableEq S]
    [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    [DecidableEq F] {d N m₀ J₀ r k : ℕ} [NeZero N]
    {W : Option S → WeierstrassCurve.Affine L}
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (τ : F →ₐ[ℚ] ℂ) (g₂ : Option S × Fin 2 → L)
    (a : Fin d → Frame (fun _ : Option S × Fin 2 => Empty) L)
    (forms : FrameForms (fun _ : Option S × Fin 2 => Empty) d)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (M : Matrix (Fin d) (Fin d) ℂ)
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (hx : ∀ l, forms.x (symbolDirections M l) = τ (algebraMap L F (a l).scalar))
    (hz : ∀ i l, forms.z i (symbolDirections M l) = τ (algebraMap L F ((a l).z i)))
    (ht : ∀ i l, forms.t i (symbolDirections M l) = τ (algebraMap L F ((a l).t i)))
    (pts : (Fin d → ZMod N) → ManyNodePoints W F N)
    (B : (Fin d → ZMod N) → Option S × Fin 2 → F) :
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix N h (ρ g)).val
      (manyNodeBoxMatrix N h (ρ g)).isUnit).toEquiv
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d N y)
    ∀ (hp : ∀ g y i j, pts (π g y) i j = torsionTranslate N g (pts y i j))
      (hb : ∀ g, ∀ y, manyPairValid pts y → ∀ i, g (B y i) = B (π g y) i)
      (hv : ∀ y, manyPairValid pts y → GridManyValues τ.toRingHom (manyPairValues pts B y)
        forms E (fun j => (grid y j : ℂ)))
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
      (∀ {k m : ℕ} {β : Type} [Fintype β] (J : ℕ)
        (V : Matrix (Fin d) (Fin d) ℂ) (r : Fin k × β) (u : BoundedFrequency d m),
        frequencyIdeal τ.toRingHom (fun _ => χ₀) (fun _ => Multiplicative.toAdd)
          (fun _ => Multiplicative.toAdd.bijective) (fun _ => V) J r u =
        globalShiftLetter J (fun y : Multiplicative (Fin d → ZMod N) =>
          realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N y.toAdd)) (-u.val))
          (V *ᵥ (fun i => -(u.val i : ℂ)))) ∧
    (let rCopies := r; ∀ {bad : ℕ} (f : BoundedFrequency d m₀ → (Multiplicative (Fin d → ZMod N)) → (Fin d → ℂ) → ℂ)
    (skipped : Finset (Multiplicative (Fin d → ZMod N))) (budget : Fintype.card (JetIndex d J₀) * skipped.card ≤ bad)
    {r R B : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hrR : r < R) (hB : 0 ≤ B)
    (hs : ∀ u g, g ∉ skipped → ∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun α => τ (coeff u g α) * ∏ j, ξ j ^ α j) (f u g ξ)),
    let err := fun (u : BoundedFrequency d m₀) (g : (Multiplicative (Fin d → ZMod N))) (ξ : Fin d → ℂ) =>
      f u g ξ - ZMod.stdAddChar (dotProduct (fun i => -(u.val i : ZMod N)) g.toAdd) *
        Complex.exp (∑ j, (M *ᵥ (fun i => -(u.val i : ℂ))) j * ξ j)
    (∀ u g, g ∉ skipped → ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      DifferentiableOn ℂ (fun t : ℂ => err u g (t • v)) (Metric.ball 0 R)) →
    (∀ u g, g ∉ skipped → ∀ ξ, ‖ξ‖ ≤ r → ‖err u g ξ‖ ≤ B) →
      (∀ (s : Fin (2*rCopies) × Fin ⌈Q484.Scales.X level ^ 3⌉₊) u, ∃ A D : Matrix (JetIndex d J₀ × (Multiplicative (Fin d → ZMod N))) (JetIndex d J₀ × (Multiplicative (Fin d → ZMod N))) ℂ,
        (productJet J₀ (coeff u)).map τ.toRingHom =
          frequencyIdeal τ.toRingHom (fun _ => χ₀) (fun _ => Multiplicative.toAdd)
            (fun _ => Multiplicative.toAdd.bijective) (fun _ => M) J₀ s u + A + D ∧
        A.rank ≤ bad ∧ (∀ i : JetIndex d J₀ × (Multiplicative (Fin d → ZMod N)), i.2 ∉ skipped → ∀ j, A i j = 0) ∧
        ∀ i j, ‖D i j‖ ≤ B / r^J₀)) ∧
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
    ∀ (Ω : Set (Fin d → ℝ)) (η C : ℝ) (m₁ H b : ℕ),
    let x := fun y : Multiplicative (Fin d → ZMod N) => torsionEquiv d N (π g₀ y.toAdd)
    let v := symbolDirections M
    0 ≤ C → (∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ C) → cut ≤ m₁^2 →
      (Finset.univ.filter (fun y : Fin d → ZMod N => ¬ manyPairValid pts y)).card +
        (Finset.univ.filter (fun z : Fin d → Fin N =>
          Metric.infDist (Q484.FourierCut.gridPoint z) Ωᶜ < 3 * η)).card ≤ bad →
    ∀ (D : ℕ) (rad δ bound : ℝ),
      (∀ u, (q u).totalDegree ≤ D) →
      1 ≤ bound → generatorBalls (forms.manyChart E) Ω η rad bound →
      (∀ u, (∑ j ∈ (q u).support,
        ‖τ (algebraMap L F ((q u).coeff j))‖) * bound ^ D ≤ (2 : ℝ)^H) →
      0 < η → 0 < rad → 0 < δ →
      (∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) →
      0 < cut → 1 ≤ C → 8 * ((b : ℝ) / rad + 2 * b / η) ≤ cut →
      (2 : ℝ)^H * (C * (2 * cut))^J₀ * (4 * (cut : ℝ) + 1)^d ≤ 2^b →
      J₀ + d < b → 2 * Real.pi ≤ C →
      (∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ C) →
    (d:ℝ) * Real.log (2 * (m₁:ℝ)^2 + 1) + H * Real.log 2 +
      J₀ * Real.log (1 + C * (m₁:ℝ)^2) ≤ uMax →
    ⌈P₀₀ * smoothR level ^ T₀⌉₊ ≤ b →
    BoxFiber (m := m) (J := J) (J₀ := J₀) («G» := (Multiplicative (Fin d → ZMod N))) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h) Sg pairWindowSignN7 P₀ (ψ g₀) A (fun l => boundedLetter m₀ l.2) M₀ direction ⌈(cut:ℝ)*smoothR level^40⌉₊ R tol ((2:ℝ)^P') := by
  intro π grid hp hb hv q level m J cut P₀₀ P' ζ hζ h₀ S₀ e ψ coeff U
  have hz0 : ζ ≠ 0 := by
    intro hz
    rw [hz, map_zero] at h₀
    exact Complex.exp_ne_zero _ h₀.symm
  obtain ⟨χ₀,hinj,hmul,hpχ,mode,_⟩ := pairRealFamilyN7 h ρ τ (Units.mk0 ζ hz0) hζ h₀
  have chars : ∀ y z, (χ₀ y z : F) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val := by
    intro y z
    rw [hpχ, Units.val_pow_eq_pow_val] <;> rfl
  have tower := pairRealScaleN7 (r := r) (K := F) h ρ M level m J S₀ τ.toRingHom ζ hζ h₀
    e J₀ cut P₀₀ ((2:ℝ)^P') ψ m₀ U χ₀ hinj hmul
  refine ⟨χ₀,hinj,hmul,chars,mode,?_,?_⟩
  · intro rCopies bad f skipped budget scale radius bound hscale hsmall hlt hbound series
    exact pairRealFixedErrorN7 (k₀:=2*r) (Copies:=Fin ⌈Q484.Scales.X level ^ 3⌉₊)
      τ ζ hζ h₀ χ₀ chars M coeff f skipped budget hscale hsmall hlt hbound series
  refine Exists.imp ?_ tower
  intro w
  refine And.imp_right (And.imp_right (And.imp_right ?_))
  intro step
  intro e₀ P₀ χ Q₀ A M₀ direction R tol g₀ Sg
  obtain ⟨κ,he,he',p,hp',run⟩ := step g₀
  refine ⟨κ,he,he',p,hp',?_⟩
  intro bad b₀ uMax A₀ T₀ hbad hd hk hy hcut hs hscale hslots hN budget hU hP hRs hA hT hfull
  intro Ω η C m₁ H b x v hC hv' hL hcard D rad δ bound hD hbound balls mass hη hrad hδ hu₀ hl ha hcut₀ cost hd₀ hC₀ hdir hu hb'
  obtain ⟨hwmax,hm,ε,hε,hprec,herr⟩ := pairRealDyadicN7 (P:=P₀₀) (Rs:=smoothR level) (T:=T₀) budget
  obtain ⟨badSet,hsize,phase,hpoint,jets⟩ :=
    pairRealRetainedN7 (J₀:=J₀) (F:=F) (L:=L) (W:=W) h ρ τ g₂ a forms E M h₂ hx hz ht pts B hp hb hv q g₀ κ ζ
      (Fin (2*r) × Fin ⌈Q484.Scales.X level ^ 3⌉₊) χ₀ Ω η cut H b bad D rad δ bound C he chars hcard hD hbound balls mass
      hη hrad hδ hu₀ hl ha hcut₀ cost hd₀ hC₀ hdir
  intro n₀ q' hq A'
  exact @run bad b₀ uMax ε A₀ T₀ hbad hd hk hy hcut hs hscale hslots hN hwmax hm hε hU hP
    hRs hA hT hfull hprec Ω η C m₁ H b x v badSet phase (symbolDirections_mulVec M)
    hC hv' hL hsize hpoint jets hu (herr b hb') n₀ q' hq A'

#print axioms pairRealSpectrumN7
end Q484.JointCrystal
