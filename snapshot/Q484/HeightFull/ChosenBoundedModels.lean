import Q484.HeightFull.ChosenScaledModels
import Q484.HeightFull.ChosenGridPowerScaled
namespace Q484.CompareFull.Split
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
theorem chosenBoundedModels {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (depth : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (s : ℂ) (hs₀ : s ≠ 0) :
    ∃ power : ℕ, ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*r))] [Nonempty (Fin ⌈(X m)^3⌉₊)]
    {F : Type} [Field F] [NumberField F]
    {D E heightLoss : ℝ} {target : Option ℝ} {K Cside C : ℝ}
    (σ : F →ₐ[ℚ] ℂ) (n : ℂ) (hn : n ≠ 0)
    {L : ℕ} (hl₀ : 1 ≤ L) (hl₁ : L ≤ m^depth) (x : MarkParam I J → Fin L)
    (act : CoordinateAut (Col I J) (m^(2*r)))
    (σ₀ : F →+* ℂ) (ζ : F) (χ : (Multiplicative (Fin d → ZMod (m^(2*r)))) → (Multiplicative (Fin d → ZMod (m^(2*r)))) →* Fˣ)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*r)))) (hroot : ζ ^ (m^(2*r)) = 1)
    (hχ : Function.Injective χ)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (op : BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (MvPolynomial (MarkParam I J) F))
    (T : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F) (lift : BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F)
    (perm : Equiv.Perm (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r)))))) (bad : BoundedFrequency d m → Finset (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    {c s₀ deleted : ℕ} (hbad : ∀ u, (bad u).card ≤ deleted)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(s₀:ℝ)))
    (hlift : ∀ u, ((lift u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 + (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    (hk : 0 < (2*r)) (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod (m^(2*r)))) (hindex : S.index = m)
    (idx : Fin ((2*r)*(⌈(X m)^3⌉₊*d)) ≃ Fin (2*r) × (Fin ⌈(X m)^3⌉₊) × Fin d)
    (ℓ : ℕ) (hℓ : ℓ ≤ m^2) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn' : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^(2*r)) (ha : (2:ℝ)^30 * (2*d+2:ℕ) ≤ K),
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
    let M := s • ((markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ).submatrix e e)ᵀ
    let h₀ := fun j => eval node (w j)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^Cside →
    (∀ (u : BoundedFrequency d m),
      ∃ (z : (Multiplicative (Fin d → ZMod (m^(2*r)))) → (Fin d → ℕ) → F) (chart cut : Finset (Multiplicative (Fin d → ZMod (m^(2*r)))))
        (S : Set (Fin d → ℝ)) (η : ℝ) (H bits : ℕ) (p : (Fin d → ℂ) → ℂ),
      (op u).map (eval node) = shiftedJet (jetIndices d (jetOrder m)) (globalJetOrder (Multiplicative (Fin d → ZMod (m^(2*r)))) d (jetOrder m)) 1 z ∧
      chart.card * R^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^(2*r)))) ∧ cut.card * R^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^(2*r)))) ∧
      retainedJets S η ℓ H bits (jetOrder m) (symbolDirections M) p ∧
      (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))) ∧
      (2*(m:ℝ)^2+1)^d * 2^H ≤ 2^(P*(smoothR m)^C) ∧
      (∀ y ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint y.toAdd)) Sᶜ) ∧
      ∀ y ∉ chart, let v := act (y.toAdd ∘ e.symm);
        3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint (v ∘ e))) Sᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ jetOrder m →
          σ (z y i) = holoMultiDeriv (symbolDirections M) i p
            (fun j => (Q484.FourierCut.gridPoint (residuePoint (v ∘ e)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) →
    (∀ g, Four (relabelGroup g S) D heightLoss m
      (globalFullTransform (fun _ : Fin (2*r) => M) (fun j => σ (h₀ j)))) →
    let state := Subtype labelsS × ((RetainedBox full m Jsize × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → (Multiplicative (Fin d → ZMod (m^(2*r)))))) × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m)))
    ∃ g y, Four (relabelGroup g S) D heightLoss m y ∧
    LocalizedLetters D E target power (K+1) Cside C S g
      y σ.toRingHom state
      (fun z => (modelReplacement labelsS full m Jsize (jetOrder m) repl w (fun _ => χ) ζ divisionQ z).map (eval node))
      H (d^(2*r)*full.card) (m^(2*r)) (gridS (2*r) m) := by
  obtain ⟨power,hpow⟩ := chosenGridPowerScaled e row col r f a depth Ω U hτ hU s hs₀
  refine ⟨power,?_⟩
  filter_upwards [hpow] with m hm
  intro _ _ F _ _ D E heightLoss target K Cside C σ n hn L hl₀ hl₁ x act σ₀ ζ χ hζ hroot hχ hval
    op T lift perm bad c s₀ deleted hbad ht hlift hd hc hk S hindex idx ℓ hℓ hl hs hn' ha
    repl R P P₁ full Jsize H labelsS node w M h₀ hside jets four
  obtain ⟨V,hVM,hh,hM,hV⟩ := hm L hl₀ hl₁ x n hn σ
  exact chosenScaledModels (D:=D) (E:=E) (heightLoss:=heightLoss) (target:=target) (power:=power)
    (K:=K) (Cside:=Cside) (C:=C) e row col f a σ U s n hn Ω hτ hU x act σ₀ ζ χ hζ hroot hχ hval
    op T lift perm bad hbad ht hlift hd hc hk S hindex idx ℓ hℓ hl hs hn' ha hside V hVM hh hM hV jets four
#print axioms chosenBoundedModels
end Q484.CompareFull.Split

