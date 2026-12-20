import Q484.HeightFull.ChosenStagePriced
import Q484.HeightFull.ChosenGeneratorScreen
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
theorem chosenStageScreened [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (depth : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (hr : 0 < r)
    (p u₀ v₀ : ℕ) (hu₀ : 41 ≤ u₀)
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
    (σ : F →ₐ[ℚ] ℂ) (g₂ : F)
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
    {Terms : Type} (hg : σ g₂ = curve.g₂)
    (terms : BoundedFrequency d m → ℕ → Finset Terms)
    (q : BoundedFrequency d m → ℕ → Terms → MvPolynomial (ChosenGenerator I J) F)
    (index : ∀ u : BoundedFrequency d m, ∀ h, Terms → Fin h → MarkParam I J)
    (small : I → F) (cut : ℕ)
    (T : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F) (lift : BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F)
    (bad : BoundedFrequency d m → Finset (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    {c s₀ deleted : ℕ} (hbad : ∀ u, (bad u).card ≤ deleted)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(s₀:ℝ)))
    (hlift : ∀ u, ((lift u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 + (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    
    (idx : Fin ((2*r)*(⌈(X m)^3⌉₊*d)) ≃ Fin (2*r) × (Fin ⌈(X m)^3⌉₊) × Fin d)
    (ha : (2:ℝ)^30 * (2*d+2:ℕ) ≤ K),
    let permG := orbitGridPerm e T₀
    let point := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F))
    let polys := fun u y k => jetCut ((chosenPsiSeries e row col (chosenGeneratorField (n:F) g₂) (point y)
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
    (m:ℝ) ≤ P → P*(smoothR m)^(u₀+v₀+50) ≤ (m:ℝ)^2 →
    ((u₀+v₀+50:ℕ):ℝ) ≤ Cside → ((u₀+v₀+50:ℕ):ℝ) ≤ C →
    target.elim 2 (fun t => max (E+3) t + 4) ≤ (u₀:ℝ) →
    ∀ (mass : ℝ) (D₁ : ℕ),
    0 ≤ mass → mass ≤ Real.exp (P*(smoothR m)^u₀) →
    (D₁:ℝ) ≤ P*(smoothR m)^u₀ →
    (∀ u, let p := MvPolynomial.map (eval node) (chosenPsiCut (terms u) (q u) (index u) small cut)
          p.totalDegree ≤ D₁ ∧ (∀ j, ‖σ (p.coeff j)‖ ≤ mass)) →
    let state := Subtype labelsS × ((RetainedBox full m Jsize × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → (Multiplicative (Fin d → ZMod (m^(2*r)))))) × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m)))
    ∃ g y, Four (relabelGroup g S) D heightLoss m y ∧
    LocalizedLetters D E target power (K+1) Cside C S g
      y σ.toRingHom state
      (fun z => (modelReplacement labelsS full m Jsize (jetOrder m) repl w (fun _ => χ) ζ divisionQ z).map (eval node))
      H (d^(2*r)*full.card) (m^(2*r)) (gridS (2*r) m) := by
  obtain ⟨C₀,hC₀,hgeo⟩ := chosenGeneratorScreen e n hpos Ω U hτ hdet periods ha₀ hb₀ curve simple zeros hd₀ hp hv
  filter_upwards [hgeo,chosenStagePriced e row col r f a depth Ω U hτ hU hr p u₀ v₀ hu₀,
    (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop).eventually
       (eventually_ge_atTop C₀)] with m geo priced large
  intro nz power S D heightLoss stage _ F _ _ E target K Cside C σ g₂ L hl₀ hl₁ x B A _ _
    β coord root β' root' hr₁ hn hn' expE ι period L₀ _ _ _ T₀ hc₁ σ₀ ζ χ hζ hroot hχ hval
    Terms hg terms q index small cut T lift bad c s₀ deleted hbad ht hlift hd hc idx ha
    permG point polys perm op repl R P P₁ full Jsize H labelsS node w hP hsize hside hC hloss mass D₁ hmass hmass' hD bound
  obtain ⟨chart,excluded,region,η,δ,W,_,hc₀,_,ht',htube,hu,hδ,hη,hW,hWm,hz,hgrid⟩ :=
    geo (2*r) (by omega) β coord root β' root' σ.toRingHom hr₁ hn hn' expE ι period L₀ T₀ hc₁
  have hw : W ≤ (m:ℝ)^p := hWm.trans (max_le le_rfl (large.trans (le_self_pow₀ (hC₀.trans large) (by omega))))
  exact priced power S D heightLoss stage (E:=E) (target:=target) (K:=K) (Cside:=Cside) (C:=C)
    σ (n:F) g₂ hn' hl₀ hl₁ x ((T₀.trans (chosenBasisChange β β' (root.trans root'.symm))).trans (chosenGridScale I n hn).symm)
    σ₀ ζ χ hζ hroot hχ hval curve hg point terms q index small cut permG T lift bad hbad ht hlift hd hc idx ha
    hP hsize hside hC hloss region η δ W mass D₁ hW hw hz hη hδ hu hmass hmass' hD chart excluded hc₀ ht' htube hgrid bound
#print axioms chosenStageScreened
end Q484.CompareFull.Split
