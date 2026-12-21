import Q484.HeightFull.ChosenMeasuredJoint
import Q484.SignedFull.DirectPsiRowField
import Q484.HeightFull.ChosenStageConjugates
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
local notation "J" => (PairIndex I)
open Q484.Signed.Direct Q484.HeightDisk
open NumberField IsDedekindDomain Q484.HeightGrid Q484.Division Q484.MovingCompare
open scoped NumberField
theorem chosenStageJoint [Nonempty (MarkParam I J)] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (depth : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (hr : 0 < r)
    (p u₀ v₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀)
    (W₀ : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (hw₀ : LongWEquation W₀ W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField W₀ W))
    {K₀ : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K₀ i)] [∀ i, IsEmpty (K₀ i)]
    (n : ℕ) (hpos : 0 < n) (hdet : U.det = 2 * Real.pi * Complex.I)
    (periods : FW.Periods) (ha₀ : (Ω (1,0)).1 = periods.a) (hb₀ : (Ω (0,1)).1 = periods.b)
    (curve : EllipticChart K₀) (simple : ∀ z, curve.S z = 0 → deriv curve.S z ≠ 0)
    (zeros : ∀ z, curve.S z = 0 → ∃ k, z = FW.period periods k)
    (hd₀ : 0 < d) (hp : 1 ≤ p) (hv : 154 ≤ v₀) (c s₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*r))] (power : ℕ)
    (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod (m^(2*r)))) (D heightLoss : ℝ),
    chosenStageModelData e row col r f a depth Ω U hτ hU power m S D heightLoss →
        ∀ [Nonempty (Fin ⌈(X m)^3⌉₊)]
    {F : Type} [Field F] [NumberField F]
    {E : ℝ} {target : Option ℝ} {K Cside C : ℝ}
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F] (τ : F →ₐ[ℚ] ℂ)
    {B A : Type} [AddCommGroup B] [AddCommGroup A]
      (β : killedBy (m^(2*r)) B ≃+ ZMod (m^(2*r)) × ZMod (m^(2*r))) (coord : B → Fin 3 → F)
      (root : ZMod (m^(2*r)) ≃+ killedBy (m^(2*r)) (Additive Fˣ))
      (hn : n.Coprime (m^(2*r)))
    (expE : (ℂ × ℂ) →+ A)
    (conj : ∀ g : F ≃ₐ[Base] F, let σ := orbitEmbedding τ g
      ∃ (β' : killedBy (m^(2*r)) B ≃+ ZMod (m^(2*r)) × ZMod (m^(2*r)))
        (root' : ZMod (m^(2*r)) ≃+ killedBy (m^(2*r)) (Additive Fˣ)) (ι : B →+ A),
        σ ((root' 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / ((m^(2*r):ℕ):ℂ)) ∧
        (∀ v : ℤ × ℤ, ι (β'.symm ((v.1 : ZMod (m^(2*r))),(v.2 : ZMod (m^(2*r))))).val =
      expE (Ω ((v.1:ℂ)/((m^(2*r):ℕ):ℂ),(v.2:ℂ)/((m^(2*r):ℕ):ℂ)))) ∧
        (∀ v z t, v ≠ 0 → expE (z,t) = ι v →
      curve.S z ≠ 0 ∧ ∀ r : Fin 3, σ (coord v r) = ![t - curve.ζ z, curve.X z, curve.Y z] r))
    (L₀ : Type) [Field L₀] [IsAlgClosed L₀] [Algebra L₀ ℂ]
    {Ground : Type} [Field Ground] [NumberField Ground] [Algebra Ground F]
    (p₀ : ℕ) [Fact p₀.Prime] (place : Ideal (𝓞 Ground)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p₀ : ℤ)})] (recvHeight : ℝ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)))]
    (fw : complexBallApproximation F),
    let V := ↥(primesOverFinset place (𝓞 F))
    ∀ (shift : V → Equiv.Perm (Multiplicative (Fin d → ZMod (m^(2*r))))) 
    (hshift : ∀ v, ∃ T₀ : CoordinateAut (Col I (PairIndex I)) (m^(2*r)), shift v = orbitGridPerm e T₀)
    (σ₀ : F →+* ℂ) (ζ : F) (χ : (Multiplicative (Fin d → ZMod (m^(2*r)))) → (Multiplicative (Fin d → ZMod (m^(2*r)))) →* Fˣ)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*r)))) (hroot : ζ ^ (m^(2*r)) = 1)
    (hχ : Function.Injective χ)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (hg : ∀ g : F ≃ₐ[Base] F, orbitEmbedding τ g (algebraMap ℚ F (W₀.c₄/12)) = curve.g₂)
    {L₁ : PsiAxis I → Type} (axis : Sigma L₁ ≃ J)
    (letter : BoundedFrequency d m → MvPolynomial (Unit × P L₁) F)
    (small : I → F) (cut : ℕ)
    (except : V → BoundedFrequency d m → Finset (Multiplicative (Fin d → ZMod (m^(2*r)))))
    (hbad : ∀ v u, (except v u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^(2*r)))))
    (idx : Fin ((2*r)*(⌈(X m)^3⌉₊*d)) ≃ Fin (2*r) × (Fin ⌈(X m)^3⌉₊) × Fin d)
    (ha : (2:ℝ)^30 * (2*d+2:ℕ) ≤ K),
    let g₂ := algebraMap ℚ F (W₀.c₄/12)
    let series := fun u => psiChartSeries g₂ n row col
      (PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W⁻¹ T₁ W₀.b₂))) axis (letter u)
    let terms := fun u => chosenTotalTerms (series u)
    let q := fun u => chosenTotalCoeff (series u)
    let P := (m:ℝ)*D^(2*exponent d (2*r))
    let P₁ := ↥((fullSelectionIndices (Fin (2*r)) ((Fin ⌈(X m)^3⌉₊) × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin (2*r) → (Fin ⌈(X m)^3⌉₊))
    let Jsize := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card Jsize × (((P₁ → ZMod (m^(2*r))) ×
      ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m))) × (Fin ((2*r)*(⌈(X m)^3⌉₊*d)) → Fin (m^(2*r)))))
    let labelsS := allowedLabels (Fin ⌈(X m)^3⌉₊) (S : Set ((Fin (2*r) → Fin d) → ZMod (m^(2*r))))

    let w := fun j : Fin (2*r) → Fin d => coefficients row col r f a F (e ∘ j)
    (m:ℝ) ≤ P → P*(smoothR m)^(u₀+v₀+v₀+50) ≤ (m:ℝ)^2 →
    ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside → ((u₀+50:ℕ):ℝ) ≤ C →
    target.elim 2 (fun t => max (E+3) t + 4) ≤ ((u₀+v₀:ℕ):ℝ) →
    (cut:ℝ) ≤ P*(smoothR m)^a₀ →
    (∀ (σ : F →ₐ[ℚ] ℂ) i, ‖σ (small i)‖ ≤ (m:ℝ)^depth) →
    (∀ (σ : F →ₐ[ℚ] ℂ) u, ((letter u).totalDegree:ℝ) ≤ P*(smoothR m)^a₀ ∧
       simplexMass (MvPolynomial.map σ.toRingHom (letter u)) ≤ Real.exp (P*(smoothR m)^a₀)) →
    let point := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F))
    let poly := fun u y k => jetCut ((chosenPsiSeries e row col (chosenGeneratorField (n:F) g₂) (point y)
      (terms u) (q u) chosenTotalIndex k).layer small) cut
    let GG := Multiplicative (Fin d → ZMod (m^(2*r)))
    let jj := jetOrder m
    let R₀ := smoothR m
    ∀ (hr₀ : 2 ≤ R₀) (hc : (s₀:ℝ) ≤ R₀^64) (costU recv arch : ℝ)
    (values : (BoundedFrequency d m) → GG → (Fin d → ℕ) → F)
    (data : jetRowCosts p₀ place jj (fun u y k (_ : Unit) => values u y k) R₀ c costU recv arch)
    (polyCost polyRecv polyArch : ℝ)
    (pdata : jetRowCosts p₀ place jj (fun u y k level => (poly u y k).coeff level) R₀ s₀ polyCost polyRecv polyArch)
    (hv₀ : 0 ≤ recvHeight)
    (precision₀ M : ℝ) (hprec : 0 ≤ precision₀) (hM : 0 ≤ M)
    (hrcv : recv ≤ M) (hbc : recvHeight + R₀^192 ≤ M),
    let Y := JetIndex d jj × GG
    let recvK := receiveField F p₀ place
    let σ : ∀ v : V, F →+* receiveField F p₀ place v := fun v => algebraMap F (receiveField F p₀ place v)
    let raw := fun u => productJet jj (values u)
    ∀ {A₀ : Type} [Field A₀] [CharZero A₀] (incl : ∀ v : V, A₀ →+* recvK v) (z : MarkParam I J → A₀),
    let x := fun v => incl v ∘ z
    let op := fun v u => waveShear (productPerm d jj (shift v)) (productJet jj (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d jj)) ×ˢ except v u
    let ee := ⌈M / (Real.log p₀ / Real.log 2)⌉₊
    let level := 2 * ee + ⌈40 * precision₀ / (Real.log p₀ / Real.log 2)⌉₊ + 1
    let deleted := Fintype.card (JetIndex d jj) * (Fintype.card GG / ⌊R₀⌋₊^40)
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ jj →
      ‖σ v (values u y j) - eval (x v)
        (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*precision₀)) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ jj → ‖σ v (values u y j)‖ ≤ (2:ℝ)^recvHeight) →
    ∀ {D₀ : ℕ}, (∀ u y k, (∑ t, k t) ≤ jj → (poly u y k).totalDegree ≤ D₀) →
    let archT := (2:ℝ)^polyArch
    let costT := 2 * polyCost
    let models := (fun (T : Matrix Y Y F) (lift : V → BoundedFrequency d m → Matrix Y Y F) =>
    ∀ (v : V) (g : F ≃ₐ[Base] F) {L : ℕ}, 1 ≤ L → L ≤ m^depth → ∀ x : MarkParam I J → Fin L,
    let σ := orbitEmbedding τ g
    let node := fun i => gridNode F (x i)
    let permG := shift v
    let perm := productPerm d (jetOrder m) permG
    let op := fun u => waveShear perm (productJet (jetOrder m) (poly u))
    let repl := fun (_ : (Fin (2*r) × (Fin ⌈(X m)^3⌉₊))) u => eraseRows ((Finset.univ (α := JetIndex d (jetOrder m))) ×ˢ except v u) (op u) * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial (MarkParam I J) F) + (lift v u).map MvPolynomial.C
    let state := Subtype labelsS × ((RetainedBox full m Jsize × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → (Multiplicative (Fin d → ZMod (m^(2*r)))))) × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m)))
    ∃ g y, Four (relabelGroup g S) D heightLoss m y ∧
    LocalizedLetters D E target power (K+1) Cside C S g
      y σ.toRingHom state
      (fun z => (modelReplacement labelsS full m Jsize (jetOrder m) repl w (fun _ => χ) ζ divisionQ z).map (eval node))
      H (d^(2*r)*full.card) (m^(2*r)) (gridS (2*r) m))
    ∃ T : Matrix Y Y F, ((1 - T).rank : ℝ) * R₀^31 ≤ (Fintype.card Y : ℝ) * (2 * (s₀:ℝ)) ∧
    let corr := fun v => waveShear (productPerm d jj (shift v)) T
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (p₀:ℝ)^level / (p₀:ℝ)^ee)^2
    let costLift := 2 * (ee:ℝ) * Real.log p₀ + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : V → (BoundedFrequency d m) → Matrix Y Y F,
    let repl : V → (BoundedFrequency d m) → Matrix Y Y (MvPolynomial (MarkParam I J) F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (MvPolynomial.C : F →+* MvPolynomial (MarkParam I J) F) + (lift v u).map MvPolynomial.C
    let family : F → Prop := fun z => ∃ v u i j m, (repl v u i j).coeff m = z
    ((1 - U).rank : ℝ) * R₀^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    models T lift ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU ∧
    ∃ E : Ideal (𝓞 F), ∀ {r N : ℕ} [NeZero N] {β : Type} [Fintype β] [DecidableEq β]
    (labels : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype labels)] [DecidableEq (Subtype labels)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (J₁ : ℕ)
    (χ : (Fin (2*r) × β) → GG → GG →* Fˣ) (ζ : F) (phase : (Fin (2*r) × β) → GG → Fin d → ZMod N)
    (ix : Fin d ≃ Col I J) (f : MvPolynomial (MarkIndex I J) ℚ) (anchor : MarkIndex I J → ℤ)
    (Z : SingleAlphabet (Fin (2*r) × β) d m → Matrix (Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → GG)) × (Fin (2*r) × β → JetIndex d jj))) (Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → GG)) × (Fin (2*r) × β → JetIndex d jj))) F)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m J₁) (Subtype labels) (fun _ u => raw u * U)
      (jetRight χ phase full J₁ jj (movingDirection β
        (fun v => pureCoordinates (2*r) (direction I J F) (ix ∘ v))) ζ labels m) l)
    (hf : aeval (projectMarks z) f = 0)
    (hM : ((Fintype.card (Fin (2*r) × β → GG) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ (2:ℝ)^M)
    {small : ℝ}
    (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (2*r) × β → GG) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2) 
    (hχ : ∀ s, Function.Injective (χ s)),
    let cost := costU + (costT + costLift + Real.log 2)
    let B := (Fintype.card Y:ℝ) * (((D₀:ℝ)+1)^Fintype.card (MarkParam I J) * (archT + archLift))
    let T := J₁ + full.card * (m-1)
    let n := Fintype.card (Fin (2*r) × β → GG) * (gridDenominator row col r f anchor)^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 F)}
    let letters := fun w => modelReplacement labels full m J₁ jj (fun _ => repl w)
      (fun v => coefficients row col r f anchor F (ix ∘ v)) χ ζ phase
    let deg := max D₀ ((J₁ + full.card*(m-1))*fixedDegree row col r f anchor)
    let C₀ := globalMass Finset.univ (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f anchor ℚ w))
    let b := max 1 (C₀ * ((deg+1:ℕ):ℝ)^fixedDegree row col r f anchor)
    let right := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          b * (1 + jj : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → GG)) × (Fin (2*r) × β → JetIndex d jj))
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log (gridDenominator row col r f anchor : ℝ)) ∧
    (∀ w l i j, (letters w l i j).totalDegree ≤ deg) ∧
    (∀ w l i j, gridIdealClear den (letters w l i j)) ∧
    (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I J) deg * max (B * ((deg+1:ℕ):ℝ)^D₀) right)) ∧
    ∀ w l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*precision₀)) (σ w (Z l i j))
      (eval (incl w ∘ z) (MvPolynomial.map (σ w) (letters w l i j))) := by

  filter_upwards [chosenStageConjugates e row col r f a depth Ω U hτ hU hr p u₀ v₀ hu₀ a₀ ha₁
    W₀ W T₁ hw₀ hflow n hpos hdet periods ha₀ hb₀ curve simple zeros hd₀ hp hv c s₀] with m run
  intro nz power S D heightLoss stage _ F _ _ E target K Cside C Base _ _ _ _ τ B A _ _
    β coord root hn expE conj L₀ _ _ _ Ground _ _ _ p₀ _ place _ _ recvHeight _ fw V shift hshift σ₀ ζ χ hζ hroot hχ hval
    hg L₁ axis letter small cut except hbad idx ha g₂ series terms q P P₁ full Jsize H labelsS w
    hP hsize hside hC hloss hcut hsmall hletters point poly GG jj R₀ hr₀ hc costU recv arch values data
    polyCost polyRecv polyArch pdata hv₀ precision₀ M hprec hM hrcv hbc Y recvK σ raw A₀ _ _
    incl z x op mask ee level ht hraw D₀ hp₀ archT costT models
  have hj : 0 < jj := by
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by
      have hh := NeZero.ne (m^(2*r))
      exact hh (by rw [h,zero_pow (by omega : 2*r ≠ 0)]))
    exact Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hm) (pow_pos (smoothR_pos m) _))
  letI : Nonempty (JetIndex d jj) := ⟨⟨fun _ => 0, by simpa [Q484.Smooth.jetDegree] using hj⟩⟩
  let freq : BoundedFrequency d m → Fin d → Set.Icc (-(m:ℤ)) (m:ℤ) :=
    fun u i => ⟨u.val i, by have h := u.property i; exact ⟨by omega,by omega⟩⟩
  have hinj : Function.Injective freq := by
    intro u v h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  letI : Fintype (BoundedFrequency d m) := Fintype.ofInjective freq hinj
  refine chosenMeasuredJoint p₀ place recvHeight fw R₀ hr₀ c s₀ hc costU recv arch values data row col poly
    polyCost polyRecv polyArch pdata hv₀ precision₀ M hprec hM hrcv hbc incl z shift except hbad ht hraw hp₀ models ?_
  intro T lift hT hlift
  exact run power S D heightLoss stage (F:=F) (E:=E) (target:=target) (K:=K) (Cside:=Cside) (C:=C)
    τ β coord root hn expE conj L₀ shift hshift σ₀ ζ χ hζ hroot hχ hval hg axis letter small cut T lift except hbad
    hT hlift idx ha hP hsize hside hC hloss hcut hsmall hletters
#print axioms chosenStageJoint
end Q484.CompareFull.Split

