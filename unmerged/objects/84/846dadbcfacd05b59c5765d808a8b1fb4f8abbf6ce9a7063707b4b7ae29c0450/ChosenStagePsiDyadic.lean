import Q484.HeightFull.ChosenStagePsi
import Q484.HeightFull.ChosenPsiDyadicMass
import Q484.HeightFull.ChosenPsiStageFee
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 14000000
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
theorem chosenStagePsiDyadic [Nonempty (MarkParam I J)] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (depth : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (hr : 0 < r)
    (p u₀ v₀ : ℕ) (hu₀ : 41 ≤ u₀) (b : ℕ) (ha₁ : b+10+4 ≤ u₀)
    (C₁ : ℝ) (hC₁ : 1 ≤ C₁) (hdepth : 1 ≤ depth)
    {Kbase : Type} [Field Kbase] [NumberField Kbase] (X₀ : I → Kbase)
    {L₁ : PsiAxis I → Type} [∀ i, Fintype (L₁ i)]
    (W₀ : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (hw₀ : LongWEquation W₀ W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField W₀ W))
    {K₀ : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K₀ i)] [∀ i, IsEmpty (K₀ i)]
    (n : ℕ) (hpos : 0 < n) (hdet : U.det = 2 * Real.pi * Complex.I)
    (periods : FW.Periods) (ha₀ : (Ω (1,0)).1 = periods.a) (hb₀ : (Ω (0,1)).1 = periods.b)
    (curve : EllipticChart K₀) (simple : ∀ z, curve.S z = 0 → deriv curve.S z ≠ 0)
    (zeros : ∀ z, curve.S z = 0 → ∃ k, z = FW.period periods k)
    (hd₀ : 0 < d) (hp : 1 ≤ p) (hv : 154 ≤ v₀) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*r))] (power : ℕ)
    (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod (m^(2*r)))) (D heightLoss : ℝ),
    chosenStageModelData e row col r f a depth Ω U hτ hU power m S D heightLoss →
        ∀ [Nonempty (Fin ⌈(X m)^3⌉₊)]
    {F : Type} [Field F] [NumberField F]
    {E : ℝ} {target : Option ℝ} {K Cside C : ℝ}
    (σ : F →ₐ[ℚ] ℂ) 
    {L : ℕ} (hl₀ : 1 ≤ L) (hl₁ : L ≤ m^depth) (x : MarkParam I J → Fin L)
    {B A : Type} [AddCommGroup B] [AddCommGroup A]
      (β : killedBy (m^(2*r)) B ≃+ ZMod (m^(2*r)) × ZMod (m^(2*r))) (coord : B → Fin 3 → F)
      (root : ZMod (m^(2*r)) ≃+ killedBy (m^(2*r)) (Additive Fˣ))
      (β' : killedBy (m^(2*r)) B ≃+ ZMod (m^(2*r)) × ZMod (m^(2*r)))
    (root' : ZMod (m^(2*r)) ≃+ killedBy (m^(2*r)) (Additive Fˣ))
    (hr₁ : σ ((root' 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / ((m^(2*r):ℕ):ℂ)))
    (hn : n.Coprime (m^(2*r))) (hn' : σ (n:F) ≠ 0)
    (expE : (ℂ × ℂ) →+ A) (ι : B →+ A)
    (period : ∀ v : ℤ × ℤ, ι (β'.symm ((v.1 : ZMod (m^(2*r))),(v.2 : ZMod (m^(2*r))))).val =
      expE (Ω ((v.1:ℂ)/((m^(2*r):ℕ):ℂ),(v.2:ℂ)/((m^(2*r):ℕ):ℂ))))
    (L₀ : Type) [Field L₀] [IsAlgClosed L₀] [Algebra L₀ ℂ]
    (T₀ : CoordinateAut (Col I (PairIndex I)) (m^(2*r)))
    (hc₁ : ∀ v z t, v ≠ 0 → expE (z,t) = ι v →
      curve.S z ≠ 0 ∧ ∀ r : Fin 3, σ (coord v r) = ![t - curve.ζ z, curve.X z, curve.Y z] r)
    (σ₀ : F →+* ℂ) (ζ : F) (χ : (Multiplicative (Fin d → ZMod (m^(2*r)))) → (Multiplicative (Fin d → ZMod (m^(2*r)))) →* Fˣ)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*r)))) (hroot : ζ ^ (m^(2*r)) = 1)
    (hχ : Function.Injective χ)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (hg : σ (algebraMap ℚ F (W₀.c₄/12)) = curve.g₂)
    [Algebra Kbase F] (axis : Sigma L₁ ≃ J)
    (letter : BoundedFrequency d m → MvPolynomial (Unit × P L₁) F)
    {deg bits : ℕ} {G : ℝ} (hG : 0 ≤ G)
    (hdeg : ∀ u, (letter u).totalDegree ≤ deg)
    (hcoeff : ∀ (ψ : F →+* ℂ) u j, ‖ψ ((letter u).coeff j)‖ ≤ Real.exp G)
    (hdeg' : (deg:ℝ) ≤ (m:ℝ)*(smoothR m)^(b+7))
    (hG' : G + bits*Real.log 2 ≤ (m:ℝ)*(smoothR m)^(b+7))
    (T : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F) (lift : BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F)
    (bad : BoundedFrequency d m → Finset (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    {c s₀ deleted : ℕ} (hbad : ∀ u, (bad u).card ≤ deleted)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(s₀:ℝ)))
    (hlift : ∀ u, ((lift u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 + (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    
    (idx : Fin ((2*r)*(⌈(X m)^3⌉₊*d)) ≃ Fin (2*r) × (Fin ⌈(X m)^3⌉₊) × Fin d)
    (ha : (2:ℝ)^30 * (2*d+2:ℕ) ≤ K),
    let small := fun i => (algebraMap Kbase F (X₀ i))⁻¹
    let cut := ⌈C₁*((m:ℝ)*D^(2*exponent d (2*r)))⌉₊
    let g₂ := algebraMap ℚ F (W₀.c₄/12)
    let series := fun u => psiChartSeries g₂ n row col
      (PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W⁻¹ T₁ W₀.b₂))) axis (letter u)
    let terms := fun u => chosenTotalTerms (series u)
    let q := fun u => chosenTotalCoeff (series u)
    let permG := orbitGridPerm e T₀
    let point := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F))
    let polys := fun u y k => jetCut ((chosenPsiSeries e row col (chosenGeneratorField (n:F) g₂) (point y)
      (terms u) (q u) chosenTotalIndex k).layer small) cut
    let perm := productPerm d (jetOrder m) permG
    let op := fun u => waveShear perm (productJet (jetOrder m) (polys u))
    let repl := fun (_ : (Fin (2*r) × (Fin ⌈(X m)^3⌉₊))) u => eraseRows (bad u) (op u) * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial (MarkParam I J) F) + (lift u).map MvPolynomial.C
    let P := (m:ℝ)*D^(2*exponent d (2*r))
    let P₁ := ↥((fullSelectionIndices (Fin (2*r)) ((Fin ⌈(X m)^3⌉₊) × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin (2*r) → (Fin ⌈(X m)^3⌉₊))
    let Jsize := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card Jsize × (((P₁ → ZMod (m^(2*r))) ×
      ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m))) × (Fin ((2*r)*(⌈(X m)^3⌉₊*d)) → Fin (m^(2*r)))))
    let labelsS := allowedLabels (Fin ⌈(X m)^3⌉₊) (S : Set ((Fin (2*r) → Fin d) → ZMod (m^(2*r))))

    let node := fun i => gridNode F (x i)
    let w := fun j : Fin (2*r) → Fin d => coefficients row col r f a F (e ∘ j)
    (m:ℝ) ≤ P → P*(smoothR m)^(u₀+v₀+50) ≤ (m:ℝ)^2 →
    ((u₀+v₀+50:ℕ):ℝ) ≤ Cside → ((u₀+v₀+50:ℕ):ℝ) ≤ C →
    target.elim 2 (fun t => max (E+3) t + 4) ≤ (u₀:ℝ) →
    let state := Subtype labelsS × ((RetainedBox full m Jsize × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → (Multiplicative (Fin d → ZMod (m^(2*r)))))) × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m)))
    ∃ g y, Four (relabelGroup g S) D heightLoss m y ∧
    LocalizedLetters D E target power (K+1) Cside C S g
      y σ.toRingHom state
      (fun z => (modelReplacement labelsS full m Jsize (jetOrder m) repl w (fun _ => χ) ζ divisionQ z).map (eval node))
      H (d^(2*r)*full.card) (m^(2*r)) (gridS (2*r) m) := by
  have hfixed : ∀ᶠ m : ℕ in atTop, ∀ (ψ : Kbase →+* ℂ) i, ‖ψ ((X₀ i)⁻¹)‖ ≤ (m:ℝ) := by
    simp only [Filter.eventually_all]
    intro ψ i
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [chosenStagePsi e row col r f a depth Ω U hτ hU hr p u₀ v₀ hu₀
    (b+10) ha₁ W₀ W T₁ hw₀ hflow n hpos hdet periods ha₀ hb₀ curve simple zeros hd₀ hp hv,
    chosenPsiDyadicMass (Unit × P L₁) b, psiStageCutPrice C₁ hC₁ (u₀+v₀+50) b,
    hfixed, eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 1)]
    with m stage₀ mass fee fixed hm hs
  intro nz power S D heightLoss stage _ F _ _ E target K Cside C σ L hl₀ hl₁ x B A _ _
    β coord root β' root' hr₁ hn hn' expE ι period L₀ _ _ _ T₀ hc₁ σ₀ ζ χ hζ hroot hχ hval
    hg _ axis letter deg bits G hG hdeg hcoeff hdeg' hG' T lift bad c s₀ deleted hbad ht hlift hd hc idx ha
    small cut g₂ series terms q permG point polys perm op repl P P₁ full Jsize H labelsS node w hP hsize hside hC hloss
  refine stage₀ power S D heightLoss stage (E:=E) (target:=target) (K:=K) (Cside:=Cside) (C:=C)
    σ hl₀ hl₁ x β coord root β' root' hr₁ hn hn' expE ι period L₀ T₀ hc₁ σ₀ ζ χ hζ hroot hχ hval
    hg axis letter small cut T lift bad hbad ht hlift hd hc idx ha hP hsize hside hC hloss ?_ ?_ ?_
  · exact (fee hP hsize hG hdeg' hG').1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (by omega)) ((Nat.cast_nonneg _).trans hP))
  · intro i
    have hi := fixed (σ.toRingHom.comp (algebraMap Kbase F)) i
    change ‖σ (algebraMap Kbase F ((X₀ i)⁻¹))‖ ≤ (m:ℝ) at hi
    rw [map_inv₀ (algebraMap Kbase F)] at hi
    exact hi.trans (le_self_pow₀ (Nat.one_le_cast.mpr hm) (by omega : depth ≠ 0))
  · intro u
    have hmul := mul_le_mul_of_nonneg_right hP (pow_nonneg (zero_le_one.trans hs) (b+10))
    exact ⟨(Nat.cast_le.mpr (hdeg u)).trans (hdeg'.trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega : b+7 ≤ b+10))
      (Nat.cast_nonneg m)).trans hmul)), (mass (letter u) (hdeg u)
      (fun ψ => hcoeff ψ u) hdeg' hG' σ.toRingHom).trans (Real.exp_le_exp.mpr hmul)⟩
#print axioms chosenStagePsiDyadic
end Q484.CompareFull.Split
