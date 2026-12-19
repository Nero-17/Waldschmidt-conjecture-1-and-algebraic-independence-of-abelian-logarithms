import Q484.HeightFull.ChosenStageModels
import Q484.HeightFull.ChosenStageDirection
import Q484.HeightFull.ChosenStageBudget
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
theorem chosenStageDualPriced {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (depth : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (hr : 0 < r)
    (p u₀ v₀ : ℕ) (hu₀ : 41 ≤ u₀) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*r))] (power : ℕ)
    (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod (m^(2*r)))) (D heightLoss : ℝ),
    chosenStageModelData e row col r f a depth Ω U hτ hU power m S D heightLoss →
        ∀ [Nonempty (Fin ⌈(X m)^3⌉₊)]
    {F : Type} [Field F] [NumberField F]
    {E : ℝ} {target : Option ℝ} {K Cside C : ℝ}
    (σ : F →ₐ[ℚ] ℂ) (n g₂ : F) (hn : σ n ≠ 0)
    {L : ℕ} (hl₀ : 1 ≤ L) (hl₁ : L ≤ m^depth) (x : MarkParam I J → Fin L)
    (act : CoordinateAut (Col I J) (m^(2*r)))
    (σ₀ : F →+* ℂ) (ζ : F) (χ : (Multiplicative (Fin d → ZMod (m^(2*r)))) → (Multiplicative (Fin d → ZMod (m^(2*r)))) →* Fˣ)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*r)))) (hroot : ζ ^ (m^(2*r)) = 1)
    (hχ : Function.Injective χ)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    {B₀ Terms : Type} {K₀ : B₀ → Type} (curve : EllipticChart K₀) (hg : σ g₂ = curve.g₂)
    (point : Multiplicative (Fin d → ZMod (m^(2*r))) → ChosenGenerator I J → F)
    (terms : BoundedFrequency d m → ℕ → Finset Terms)
    (q : BoundedFrequency d m → ℕ → Terms → MvPolynomial (ChosenGenerator I J) F)
    (index : ∀ u : BoundedFrequency d m, ∀ h, Terms → Fin h → MarkParam I J)
    (small : I → F) (cut : ℕ)
    (permG : Equiv.Perm (Multiplicative (Fin d → ZMod (m^(2*r)))))
    (T : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F) (lift : BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F)
    (bad : BoundedFrequency d m → Finset (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    {c s₀ deleted : ℕ} (hbad : ∀ u, (bad u).card ≤ deleted)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(s₀:ℝ)))
    (hlift : ∀ u, ((lift u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 + (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    
    (idx : Fin ((2*r)*(⌈(X m)^3⌉₊*d)) ≃ Fin (2*r) × (Fin ⌈(X m)^3⌉₊) × Fin d)
    (ha : (2:ℝ)^30 * (2*d+2:ℕ) ≤ K),
    let polys := fun u y k => jetCut ((chosenPsiSeries e row col (chosenGeneratorField n g₂) (point y)
      (terms u) (q u) (index u) k).layer small) cut
    let perm := productPerm d (jetOrder m) permG
    let op := fun u => waveShear perm (productJet (jetOrder m) (polys u))
    let repl := fun (_ : (Fin (2*r) × (Fin ⌈(X m)^3⌉₊))) u => eraseRows (bad u) (op u) * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial (MarkParam I J) F) + (lift u).map MvPolynomial.C
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d (2*r))
    let P₁ := ↥((fullSelectionIndices (Fin (2*r)) ((Fin ⌈(X m)^3⌉₊) × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin (2*r) → (Fin ⌈(X m)^3⌉₊))
    let Jsize := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card Jsize × (((P₁ → ZMod (m^(2*r))) ×
      ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m))) × (Fin ((2*r)*(⌈(X m)^3⌉₊*d)) → Fin (m^(2*r)))))
    let labelsS := allowedLabels (Fin ⌈(X m)^3⌉₊) (S : Set ((Fin (2*r) → Fin d) → ZMod (m^(2*r))))

    let node := fun i => gridNode F (x i)
    let w := fun j : Fin (2*r) → Fin d => coefficients row col r f a F (e ∘ j)
    (m:ℝ) ≤ P → P*(smoothR m)^(u₀+v₀+v₀+50) ≤ (m:ℝ)^2 →
    ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside → ((u₀+50:ℕ):ℝ) ≤ C →
    target.elim 2 (fun t => max (E+3) t + 4) ≤ ((u₀+v₀:ℕ):ℝ) →
    let b := chosenGeneratorChart curve e σ.toRingHom n hn Ω U hτ
    ∀ (region : Set (Fin d → ℝ)) (η δ B mass : ℝ) (D₁ : ℕ),
    let ρ := ((smoothR m)^v₀)⁻¹
    ∀ (hB : 1 ≤ B) (hBm : B ≤ (m:ℝ)^p) (hz : generatorBalls b region η ρ B)
    (hη : ρ ≤ η) (hδ : 0 < δ)
    (hu : ∀ x ∈ region, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hmass : 0 ≤ mass) (hmass' : mass ≤ Real.exp (P*(smoothR m)^u₀))
    (hD : (D₁:ℝ) ≤ P*(smoothR m)^u₀)
    (chart excluded : Finset ((Multiplicative (Fin d → ZMod (m^(2*r))))))
    (hc₀ : chart.card * R^40 ≤ Fintype.card ((Multiplicative (Fin d → ZMod (m^(2*r))))))
    (ht : excluded.card * R^40 ≤ Fintype.card ((Multiplicative (Fin d → ZMod (m^(2*r))))))
    (htube : ∀ y ∉ excluded, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint y.toAdd)) regionᶜ)
    (hgrid : ∀ y ∉ chart, let u := act (y.toAdd ∘ e.symm)
      3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint (u ∘ e))) regionᶜ →
      let p := fun j => (Q484.FourierCut.gridPoint (residuePoint (u ∘ e)) j : ℂ)
      (∀ j, σ (point (permG y) j) = b p j) ∧
      ∀ i, curve.S (chosenArguments e (σ n) hn Ω U.det hτ p (chosenAxis i 0)) ≠ 0),
    (∀ u, let p := MvPolynomial.map (eval node) (chosenPsiCut (terms u) (q u) (index u) small cut)
          p.totalDegree ≤ D₁ ∧ (∀ j, ‖σ (p.coeff j)‖ ≤ mass)) →
    let state := Subtype labelsS × ((RetainedBox full m Jsize × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → (Multiplicative (Fin d → ZMod (m^(2*r)))))) × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m)))
    ∃ g y, Four (relabelGroup g S) D heightLoss m y ∧
    LocalizedLetters D E target power (K+1) Cside C S g
      y σ.toRingHom state
      (fun z => (modelReplacement labelsS full m Jsize (jetOrder m) repl w (fun _ => χ) ζ divisionQ z).map (eval node))
      H (d^(2*r)*full.card) (m^(2*r)) (gridS (2*r) m) := by
  obtain ⟨A,hA⟩ := chosenStageDirection e row col a depth Ω U hτ hU
  filter_upwards [hA,chosenStageBudget d (2*r) (max A p) (Fintype.card (ChosenGenerator I J)) (u₀+v₀) v₀
    (by omega) (by omega),chosenStageBudget d (2*r) (max A p) (Fintype.card (ChosenGenerator I J)) u₀ 0 (by omega) hu₀, eventually_ge_atTop 1,smooth_top.eventually (eventually_ge_atTop 1)] with m dir budget low hm hs
  intro nz power S D heightLoss stage _ F _ _ E target K Cside C σ n g₂ hn L hl₀ hl₁ x act σ₀ ζ χ hζ hroot hχ hval
    B₀ Terms K₀ curve hg point terms q index small cut permG T lift bad c s₀ deleted hbad ht hlift hd hc idx ha
    polys perm op repl R P P₁ full Jsize H labelsS node w hP hsize hside hC hloss b region η δ B mass D₁ ρ
    hB hBm hz hη hδ hu hmass hmass' hD chart excluded hc₀ ht' htube hgrid bound
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < ρ := inv_pos.mpr (pow_pos (smoothR_pos m) _)
  have hpp : 0 ≤ P := (Nat.cast_nonneg _).trans hP
  have hdub := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega : u₀ ≤ u₀+v₀)) hpp
  have hsmall := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega : u₀+0+50 ≤ u₀+v₀+v₀+50)) hpp).trans hsize
  have hb' := hBm.trans (pow_le_pow_right₀ hm₁ (le_max_right A p))
  have ht'₀ := pow_le_pow_right₀ hm₁ (le_max_left A p)
  obtain ⟨hl,hℓ,hn',side,_,hcut,cost₀,hd',hε,_⟩ :=
    budget hP hsize hside (hD.trans hdub) (hmass'.trans (Real.exp_le_exp.mpr hdub)) hB hb' dir.1 ht'₀ (le_refl ρ) hη hloss
  obtain ⟨_,_,_,_,hmass₁,_,_,_,_,hW⟩ :=
    low hP hsmall hC hD hmass' hB hb' dir.1 ht'₀ (le_refl _) (le_refl _) (le_refl _)
  have hH := Nat.ceil_mono (mul_le_mul_of_nonneg_right hdub (by positivity : 0 ≤ ((smoothR m)^2)^2))
  have cost := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hH) (by positivity)) (by positivity)).trans cost₀
  exact stage (E:=E) (target:=target) (K:=K) (Cside:=Cside) (C:=C)
    σ n g₂ hn hl₀ hl₁ x act σ₀ ζ χ hζ hroot hχ hval curve hg point terms q index small cut permG T lift bad
    hbad ht hlift hd hc idx _ hℓ hl hs hn' ha side region η ρ δ B ((m:ℝ)^A) mass D₁ _ _ hB hz hmass₁
    (hp.trans_le hη) hp hδ hu hl dir.1 hcut cost hd' dir.2.1 (dir.2.2 L hl₀ hl₁ x (σ n) hn)
    hmass chart excluded hc₀ ht' hε hW htube hgrid bound
#print axioms chosenStageDualPriced
end Q484.CompareFull.Split
