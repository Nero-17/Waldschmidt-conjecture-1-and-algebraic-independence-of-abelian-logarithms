import Q484.HeightFull.ChosenStageDualPsiBudget
import Q484.Quant.Galois
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3800000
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
theorem chosenStageConjugates [Nonempty (MarkParam I J)] [Fintype (Col I J)] [DecidableEq (Col I J)]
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
    {V : Type} (shift : V → Equiv.Perm (Multiplicative (Fin d → ZMod (m^(2*r))))) 
    (hshift : ∀ v, ∃ T₀ : CoordinateAut (Col I (PairIndex I)) (m^(2*r)), shift v = orbitGridPerm e T₀)
    (σ₀ : F →+* ℂ) (ζ : F) (χ : (Multiplicative (Fin d → ZMod (m^(2*r)))) → (Multiplicative (Fin d → ZMod (m^(2*r)))) →* Fˣ)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*r)))) (hroot : ζ ^ (m^(2*r)) = 1)
    (hχ : Function.Injective χ)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (hg : ∀ g : F ≃ₐ[Base] F, orbitEmbedding τ g (algebraMap ℚ F (W₀.c₄/12)) = curve.g₂)
    {L₁ : PsiAxis I → Type} (axis : Sigma L₁ ≃ J)
    (letter : BoundedFrequency d m → MvPolynomial (Unit × P L₁) F)
    (small : I → F) (cut : ℕ)
    (T : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F) (lift : V → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F)
    (except : V → BoundedFrequency d m → Finset (Multiplicative (Fin d → ZMod (m^(2*r)))))
    (hbad : ∀ v u, (except v u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^(2*r)))))
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(s₀:ℝ)))
    (hlift : ∀ v u, ((lift v u).rank:ℝ)*(smoothR m)^31 ≤ ((Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^(2*r)))) / ⌊smoothR m⌋₊^40) : ℕ):ℝ)*(smoothR m)^31 + (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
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
    ∀ (v : V) (g : F ≃ₐ[Base] F) {L : ℕ}, 1 ≤ L → L ≤ m^depth → ∀ x : MarkParam I J → Fin L,
    let σ := orbitEmbedding τ g
    let node := fun i => gridNode F (x i)
    let permG := shift v
    let point := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F))
    let polys := fun u y k => jetCut ((chosenPsiSeries e row col (chosenGeneratorField (n:F) g₂) (point y)
      (terms u) (q u) chosenTotalIndex k).layer small) cut
    let perm := productPerm d (jetOrder m) permG
    let op := fun u => waveShear perm (productJet (jetOrder m) (polys u))
    let repl := fun (_ : (Fin (2*r) × (Fin ⌈(X m)^3⌉₊))) u => eraseRows ((Finset.univ (α := JetIndex d (jetOrder m))) ×ˢ except v u) (op u) * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial (MarkParam I J) F) + (lift v u).map MvPolynomial.C
    let state := Subtype labelsS × ((RetainedBox full m Jsize × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → (Multiplicative (Fin d → ZMod (m^(2*r)))))) × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m)))
    ∃ g y, Four (relabelGroup g S) D heightLoss m y ∧
    LocalizedLetters D E target power (K+1) Cside C S g
      y σ.toRingHom state
      (fun z => (modelReplacement labelsS full m Jsize (jetOrder m) repl w (fun _ => χ) ζ divisionQ z).map (eval node))
      H (d^(2*r)*full.card) (m^(2*r)) (gridS (2*r) m) := by
  filter_upwards [chosenStageDualPsiBudget e row col r f a depth Ω U hτ hU hr p u₀ v₀ hu₀ a₀ ha₁
    W₀ W T₁ hw₀ hflow n hpos hdet periods ha₀ hb₀ curve simple zeros hd₀ hp hv c s₀] with m run
  intro nz power S D heightLoss stage _ F _ _ E target K Cside C Base _ _ _ _ τ B A _ _
    β coord root hn expE conj L₀ _ _ _ V shift hshift σ₀ ζ χ hζ hroot hχ hval
    hg L₁ axis letter small cut T lift except hbad ht hlift idx ha g₂ series terms q P P₁ full Jsize H labelsS w
    hP hsize hside hC hloss hcut hsmall hletters v g L hl₀ hl₁ x
  refine (conj g).elim fun β' h => h.elim fun root' h' => h'.elim fun ι facts => ?_
  refine (hshift v).elim fun T₀ hs => ?_
  have hn' : orbitEmbedding τ g (n:F) ≠ 0 := by simp [hpos.ne']
  exact run power S D heightLoss stage (F:=F) (E:=E) (target:=target) (K:=K) (Cside:=Cside) (C:=C)
    (orbitEmbedding τ g) hl₀ hl₁ x β coord root β' root' facts.1 hn hn' expE ι facts.2.1 L₀ v shift T₀ hs facts.2.2
    σ₀ ζ χ hζ hroot hχ hval (hg g) axis letter small cut T lift except hbad ht hlift idx ha
    hP hsize hside hC hloss hcut (hsmall (orbitEmbedding τ g)) (hletters (orbitEmbedding τ g))
#print axioms chosenStageConjugates
end Q484.CompareFull.Split

