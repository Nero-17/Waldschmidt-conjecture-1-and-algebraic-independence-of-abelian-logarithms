import Q484.SingleCrystal.ChainWideNodePhysical
import Q484.JointCrystal.CurveBoxPhysicalEvent
noncomputable section
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor


open Q484.PositiveSection Q484.Crystal Q484.JointCrystal
open Q484.Upper Q484.Stopping Q484.Corners Q484.Compression Q484.Criterion Q484.Tensor WeierstrassCurve.Affine
attribute [local instance] modeLabelsFintype
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 40000
variable {I L : Type} [Fintype I] [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] [Field L] [NumberField L] {d : ℕ}

    (f : Col I (PairIndex I) ≃ Fin d)
    (E₀ : EllipticChart (Labels (upperMarks (I := I))))
    (Λ η : ℤ × ℤ →+ ℂ) (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
set_option quotPrecheck false
local notation "Lab" => Labels (upperMarks (I := I))
local notation "e" => ((modeColumns I).trans f)
local notation "s" => (columnFlip ∘ f.symm)
local notation "M₁" => (manyNodeFrameBasis f (twistPeriods Λ η) βbase γ₀ (manyNodeFrameCross (fun i j => E₀.ζ (E₀.q i j)) E₀.q))
theorem chainWideNodeBox (hΩ : (twistPeriods Λ η).det = twistTau)
    (periods : FW.Periods) 
    (fw : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i)) (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k₁, Λ k₁ = FW.period periods k₁)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k₁, z = FW.period periods k₁)
    {G : Type*} [AddCommGroup G] (π : ℂ →+ G) (period : ∀ k₁, π (FW.period periods k₁) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
    (g₂ : L) (Y : ∀ i, Lab i → L) (imag : L)
    (k₁ p v c d₀ : ℕ) (hk : 2 ≤ k₁) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hd : 0 < d) (hd₀ : 4 < d₀) (B : ℝ) (hB : 1 ≤ B) (hM : ∀ i j, ‖M₁ i j‖ ≤ B)
    (n D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀)
    {m D : ℕ → ℕ} (scale : PaperScale m D) {a : ℝ} (ha : 0 < a) {T₀ : ℝ} (hT : 0 ≤ T₀) (C : ℝ) :
    let b := max (v+3) (max (d₀+1) (k₁+66+2) + 1)
    let dBox := max (k₁+75) (b+6)
    ((dBox+6:ℕ):ℝ)+1+T₀+(k₁:ℝ)+70+((v:ℝ)+1)+1+20 ≤ C →
    ∀ᶠ i in atTop,
    let x := smoothR (m i)
    let P := precision a (m i) (D i)
    let P₀ := precision 0 (m i) (D i)
    let M := ⌈P₀ * x ^ ((dBox+1:ℕ):ℝ)⌉₊
    let deg := ((n+1) * (D₀+d₁+2) + 2) * (M+1)
    let B₀ := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    let side := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*x^C⌋₊
    let J₀ := m i * ⌈x⌉₊^(k₁+65)
    let β := Fin ⌈Q484.Scales.X (m i)^3⌉₊
    let Wmax := (2:ℝ)^((m i:ℝ)*x^((dBox+10:ℕ):ℝ))
    let N := m i ^ k₁
    ∀ [NeZero N] [Nonempty β] {T K : Type} [Field K] [NumberField K] [Algebra L K] [IsScalarTower ℚ L K] {k : ℕ}
    {E A₀ A₁ : Type} [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [DistribMulAction (K ≃ₐ[L] K) E] [DistribMulAction (K ≃ₐ[L] K) A₀] [DistribMulAction (K ≃ₐ[L] K) A₁]
    (P₂ Q : E) (hQ : N • Q = P₂) (fixed : ∀ g : K ≃ₐ[L] K, g • P₂ = P₂)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    [DecidableEq K]
    (W₀ W₁ : WeierstrassCurve.Affine L)
    (base : E → I → A₁) (mark : ∀ i, upperMarks i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange K)) (φ₁ : A₁ → Point (W₁.baseChange K))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → K)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → K)


    (hq : ∀ (g : K ≃ₐ[L] K) z i, g • base z i = base (g • z) i)
    (hd' : ∀ (g : K ≃ₐ[L] K) i j, g • mark i j = mark i j)

    (he₀ : ∀ (g : K ≃ₐ[L] K) (y : A₀), φ₀ (g • y) = Point.map (W' := W₀) g.toAlgHom (φ₀ y))
    (he₁ : ∀ (g : K ≃ₐ[L] K) (y : A₁), φ₁ (g • y) = Point.map (W' := W₁) g.toAlgHom (φ₁ y))
    (hb : ∀ (g : K ≃ₐ[L] K) (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁), manyNodeDoubleGood base mark r z a b →
      ∀ i, g (vec r z a b i) = vec r (g • z) (fun j => g • a j) (fun j => g • b j) i)
    (hc' : ∀ (g : K ≃ₐ[L] K) (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁), manyNodeDoubleGood base mark r z a b →
      ∀ i j, g (tor r z a b i j) = tor r (g • z) (fun j => g • a j) (fun j => g • b j) i j),
    let ok := manyNodeDoubleGood (N := N) (A₀ := A₀) base mark
    let data := manyNodeDoublePhysical (K:=L) (F:=K) W₀ W₁ base mark φ₀ φ₁ vec tor
    let ρ := columnProduct (columnLinear N P₂ Q hQ fixed basis) (doublePure N β₀ β₁)
    let keep := manyNodeDoubleRows P₂ Q hQ basis β₀ β₁ f.symm ok
    let values := manyNodeDoubleRows P₂ Q hQ basis β₀ β₁ f.symm data
    let σ := wordRepresentation k₁ ρ
    ∀
    (S₀ : AddSubgroup (((Fin k₁) → Col I (PairIndex I)) → ZMod N)) (τ₀ : K →ₐ[ℚ] ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = ZMod.stdAddChar (1 : ZMod N))
    (idx : Fin k ≃ (Fin k₁) × β × Fin d) (slot : T → Fin k₁ ↪ Fin k)

    (Cdel pack C₀ : ℝ),
    let w := b+7
    let Z := periodForms e (fullPeriods f (twistPeriods Λ η) βbase γ₀) s
    let Mnode := fun _ : Fin k₁ => M₁
    let W := fun i => frameW g₂ Y (Q484.JointCrystal.signedFrame (L := L) e s i)
    let pt := fun y => MarkedProjection.point (keep y) (values y)
    let cutoff := ⌈P₀ * x^((d₀+1:ℕ):ℝ)⌉₊
    τ₀ (algebraMap L K imag) = Complex.I →
    τ₀ (algebraMap L K g₂) = E₀.g₂ →
    (∀ i j, τ₀ (algebraMap L K (Y i j)) = E₀.Y (E₀.q i j)) →
    (m i:ℝ) ≤ pack → pack * x^(w+v+50) ≤ (m i:ℝ)^2 → ((w+v+50:ℕ):ℝ) ≤ C₀ →
    1 + 2 * ((c+2 : ℕ) : ℝ) ≤ Cdel*x →
    (∀ y, keep y → GridValues τ₀.toRingHom (values y) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N y) j : ℂ))) →
    (∀ y : Multiplicative (Fin d → ZMod N), (∀ t, ∀ u ∈ hpPoleMarks E₀ t, ∀ j, Z.z t (hpComplexCenter y) - u ≠ FW.period periods j) → keep y.toAdd) →
    ∃ (q : ((Fin k₁ × Fin ⌈(Q484.Scales.X (m i))^3⌉₊) × BoundedFrequency d (m i)) → MvPolynomial (Unit × MarkedProjection.P Lab) L) (bitsQ bad : ℕ) (H : ℝ),
    (∀ u, (q u).totalDegree ≤ deg) ∧
    (∀ u (ψ : L →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ B₀ * Real.exp (F₀ * P₀) + 2) ∧
    (∀ u j, ∃ a b : ℤ, (2:L)^bitsQ * (q u).coeff j = (a:L) + (b:L)*imag) ∧
    (bitsQ:ℝ) * Real.log 2 ≤ ((m i):ℝ)*x^(b+7) ∧
    bad * ⌊x⌋₊ ^ 40 ≤ 2 * Fintype.card (Multiplicative (Fin d → ZMod ((m i)^k₁))) ∧ 1 ≤ H ∧ H + 1 ≤ (2:ℝ)^(((m i):ℝ)*x^(d₀-4)) ∧
    let raw := fun u => productJet J₀ (fun y : Multiplicative (Fin d → ZMod N) => jetAtPoint (MarkedProjection.denom Lab) W q (pt y.toAdd) u)
    (let J := wideJet k₁ (m i);     ∀ (χ : (Multiplicative (Fin d → ZMod ((m i)^k₁))) → (Multiplicative (Fin d → ZMod ((m i)^k₁))) →* Kˣ), (∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ {r : ℕ} (idx : Fin r ≃ Fin k₁ × Fin ⌈(Q484.Scales.X (m i))^3⌉₊ × Fin d)
      (pick : Fin k₁ → Fin ⌈(Q484.Scales.X (m i))^3⌉₊ × Fin d)
      (z : Fin k₁ → ℤ), (∀ a, (z a).natAbs ≤ (m i)) →
      let Z₀ := globalShiftIdeal τ₀.toRingHom J (fun _ => χ) divisionQ divisionQ_bijective (fun a => Mnode a.1) idx
        (activeShift (activeEmbedding idx pick) z)
      (∀ a i j, ‖Z₀ a i j‖ ≤ H) ∧
      ∀ a : (Fin k₁ × Fin ⌈(Q484.Scales.X (m i))^3⌉₊), ∃ L E' : Matrix (JetIndex d (wideJet k₁ (m i)) × (Multiplicative (Fin d → ZMod ((m i)^k₁)))) (JetIndex d (wideJet k₁ (m i)) × (Multiplicative (Fin d → ZMod ((m i)^k₁)))) ℂ,
        (raw (a,activeFrequency (m:=(m i)) idx pick z a)).map τ₀.toRingHom = Z₀ a + L + E' ∧
        L.rank ≤ bad * (jetIndices d J).card ∧
        ∀ i j, ‖E' i j‖ ≤ (1/2:ℝ)^(cutoff/4) ) ∧
    ∀ (pick : (T × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁))) × (Fin k₁ × β) → ((Fin k₁ × β) × BoundedFrequency d (m i)))
    (event : (K ≃ₐ[L] K) → Prop),
    ∃ χ₀ : (Multiplicative (Fin d → ZMod N)) → (Multiplicative (Fin d → ZMod N)) →* Kˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    (∀ y z : (Multiplicative (Fin d → ZMod N)), (χ₀ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val) ∧
    ∃ w : ↥(allSelections (Fin k₁) (β × Fin d)) → ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ) ⊕ ((Fin k₁) → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k₁) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ f.symm))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin k₁)) f.symm)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin k₁) × β => χ₀
    let Q₀ := fun _ : (Fin k₁) × β => fun x : (Multiplicative (Fin d → ZMod N)) => x.toAdd
    let A := letterBlocks («G» := (Multiplicative (Fin d → ZMod N))) P₀ (collapsedFull ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ) ((Fin k₁) → β)) (m i) (jetOrder (m i)) J₀ (towerLetter slot) towerSign (fun l => raw (pick l)) w χ ζ Q₀
    let M₀ := fun _ : Fin k₁ => M₁
    let direction := pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ f.symm)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : (K ≃ₐ[L] K), event g₀ →
    let Sg := S₀.map (σ g₀).toAddEquiv.toAddMonoidHom
    BoxStageInput (m := m i) (J := jetOrder (m i)) (J₀ := J₀) («G» := (Multiplicative (Fin d → ZMod N))) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin k₁)) f.symm) Sg P₀ (Q484.Quant.orbitEmbedding τ₀ g₀).toRingHom M₀ direction side R tol A Wmax := by
  intro b dBox hC
  let A := periodForms e (analyticMatrix e (twistPeriods Λ η) (pureExtend βbase) (centerExtend γ₀)) s
  have axes : ∀ i, ∃ a b : Fin d, a ≠ b ∧
      (A.z i (Pi.single a 1) = periods.a ∨ A.z i (Pi.single a 1) = -periods.a) ∧
      (A.z i (Pi.single b 1) = periods.b ∨ A.z i (Pi.single b 1) = -periods.b) := by
    intro i
    refine ⟨logIndex e i 0, logIndex e i 1, by simp [logIndex], ?_, ?_⟩
    · unfold A
      rw [hpPoleAxis]
      split <;> simp [twistPeriods,period_eq,FW.period]
    · unfold A
      rw [hpPoleAxis]
      split <;> simp [twistPeriods,period_eq,FW.period]
  filter_upwards [scale.m_top.eventually (chainWideNodePhysical f E₀ Λ η βbase γ₀ hΩ periods fw hadd sigma period_eq zeros π period free add g₂ Y imag k₁ p v c d₀ hk hp hv hd hd₀ B hB hM n D₀ d₁ hQ hF),
    scale.m_top.eventually (hp_geometry_eventually (p := p) _ E₀ periods (hpPoleMarks E₀) axes hd (by omega) hv),
    scale.m_top.eventually (A.physical E₀ periods (hpPoleMarks E₀) sigma.simple zeros (hpPoleOrigin E₀) (hpPoleSigns E₀) add hv),
    scale.m_top.eventually (eventually_ge_atTop 2),
    curveBoxPhysicalEvent f.symm (twistPeriods Λ η).adjugate 1 (manyNodeFrameMark βbase γ₀)
      (manyNodeFrameCross (fun i j => E₀.ζ (E₀.q i j)) E₀.q) scale hk ha dBox (le_max_left _ _) hT v p C hC n D₀ d₁ Q₀ F₀] with i phys hg hp' hm run
  intro x P P₀ M deg B₀ side J₀ β Wmax N instN instβ T K instK instNF alg tower k
    E A₀ A₁ _ _ _ _ _ _ P₂ Q hQ' fixed basis β₀ β₁ _ W₀ W₁ base mark φ₀ φ₁ vec tor hq hd' he₀ he₁ hb hc' ok data ρ keep values
    σ S₀ τ₀ ζ hζ h₀ idx slot Cdel pack C₀ w Z Mnode W pt cutoff hi h₂ hY hpack hpack' hC₀ hreserve hval hok
  obtain ⟨q,bits,bad,H,hdeg,hcoeff,hden,hbits,hbad,hH,hH',herr⟩ := phys K τ₀.toRingHom ζ h₀ hi h₂ hY
    (fun y => keep y.toAdd) (fun y => values y.toAdd) Cdel pack C₀ hpack hpack' hC₀ hreserve (fun y => hval y.toAdd) hok (D i)
  refine ⟨q,bits,bad,H,hdeg,hcoeff,hden,hbits,hbad,hH,hH',herr,?_⟩
  intro pick event
  have hN : 1 < N := one_lt_pow₀ (show 1 < m i from hm) (by omega : k₁ ≠ 0)
  haveI : Fact (1 < N) := ⟨hN⟩
  have hphase : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N) := by
    rw [h₀,ZMod.stdAddChar_apply,ZMod.toCircle_apply,ZMod.val_one]
    simp
    <;> congr 1 <;> ring
  exact run (T:=T) (K:=K) (L:=L) P₂ Q hQ' fixed basis β₀ β₁ W₀ W₁ base mark φ₀ φ₁ vec tor hq hd' he₀ he₁ hb hc'
    S₀ τ₀ ζ hζ hphase idx slot E₀ e _ s
    (manyNodeFrameAxes f (twistPeriods Λ η) βbase γ₀ (fun i j => E₀.ζ (E₀.q i j)) E₀.q hΩ)
    g₂ Y q pick hdeg hcoeff event periods (hpPoleMarks E₀) _
    (hg k₁ (by omega) (fun y => keep y.toAdd) hok hp') h₂ hY hval
#print axioms chainWideNodeBox
end Q484.Height
