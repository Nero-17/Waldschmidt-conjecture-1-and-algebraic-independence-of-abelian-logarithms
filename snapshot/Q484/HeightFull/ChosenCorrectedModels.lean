import Q484.HeightFull.ChosenPhysicalModels
import Q484.HeightFull.ChosenGridFee
namespace Q484.CompareFull.Split
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F : Type} [Field F]


open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {r d m : ℕ} [NeZero (m^(2*r))]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin (2*r) × β)
local notation "G" => Multiplicative (Fin d → ZMod (m^(2*r)))
local notation "A₀" => (JetIndex d (jetOrder m) × G)


theorem chosenCorrectedModels [NumberField F]  [Nonempty β]
    {D E heightLoss : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}

    {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    {L : ℕ} (x : MarkParam I J → Fin L)
    (act : CoordinateAut (Col I J) (m^(2*r)))
    (σ₀ : F →+* ℂ) (ζ : F) (χ : G → G →* Fˣ)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*r)))) (hroot : ζ ^ (m^(2*r)) = 1)
    (hχ : Function.Injective χ)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    {Vars : Type} (scale : ℕ) (labels : Vars → Option (MarkIndex I J))
    (op : BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F))
    (T : Matrix A₀ A₀ F) (lift : BoundedFrequency d m → Matrix A₀ A₀ F)
    (perm : Equiv.Perm A₀) (bad : BoundedFrequency d m → Finset A₀)
    {c s₀ deleted : ℕ} (hbad : ∀ u, (bad u).card ≤ deleted)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card A₀:ℝ)*(2*(s₀:ℝ)))
    (hlift : ∀ u, ((lift u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 + (Fintype.card A₀:ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card A₀)
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    (hk : 0 < (2*r)) (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod (m^(2*r)))) (hindex : S.index = m)
    (idx : Fin ((2*r)*(⌈(X m)^3⌉₊*d)) ≃ Fin (2*r) × β × Fin d)
    (ℓ : ℕ) (hℓ : ℓ ≤ m^2) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn' : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^(2*r)) (ha : (2:ℝ)^30 * (2*d+2:ℕ) ≤ K) :
    let repl := fun (_ : R₀) u => eraseRows (bad u) (op u) * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial Vars F) + (lift u).map MvPolynomial.C
    let site := fun j => (signedSite row col scale labels x j : F)
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d (2*r))
    let P₁ := ↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin (2*r) → β)
    let Jsize := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card Jsize × (((P₁ → ZMod (m^(2*r))) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin ((2*r)*(⌈(X m)^3⌉₊*d)) → Fin (m^(2*r)))))
    let labelsS := allowedLabels β (S : Set ((Fin (2*r) → Fin d) → ZMod (m^(2*r))))

    let node := fun i => gridNode F (x i)
    let w := fun j : Fin (2*r) → Fin d => coefficients row col r f a F (e ∘ j)
    let M := ((markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ).submatrix e e)ᵀ
    let h₀ := fun j => eval node (w j)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^Cside →
    ∀ V : Matrix (Fin d) (Fin d) ℂ, V * M = 1 →
    (∀ i, ‖σ (h₀ i)‖ ≤ (m:ℝ)^power) →
    (∀ i j, ‖M i j‖ ≤ (m:ℝ)^power) → (∀ i j, ‖V i j‖ ≤ (m:ℝ)^power) →
    (∀ (u : BoundedFrequency d m),
      ∃ (z : G → (Fin d → ℕ) → F) (chart cut : Finset G)
        (S : Set (Fin d → ℝ)) (η : ℝ) (H bits : ℕ) (p : (Fin d → ℂ) → ℂ),
      (op u).map (eval site) = shiftedJet (jetIndices d (jetOrder m)) (globalJetOrder G d (jetOrder m)) 1 z ∧
      chart.card * R^40 ≤ Fintype.card G ∧ cut.card * R^40 ≤ Fintype.card G ∧
      retainedJets S η ℓ H bits (jetOrder m) (symbolDirections M) p ∧
      (Fintype.card A₀:ℝ)*(1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))) ∧
      (2*(m:ℝ)^2+1)^d * 2^H ≤ 2^(P*(smoothR m)^C) ∧
      (∀ y ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint y.toAdd)) Sᶜ) ∧
      ∀ y ∉ chart, let v := act (y.toAdd ∘ e.symm);
        3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint (v ∘ e))) Sᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ jetOrder m →
          σ (z y i) = holoMultiDeriv (symbolDirections M) i p
            (fun j => (Q484.FourierCut.gridPoint (residuePoint (v ∘ e)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) →
    (∀ g, Four (relabelGroup g S) D heightLoss m
      (globalFullTransform (fun _ : Fin (2*r) => M) (fun j => σ (h₀ j)))) →
    let state := Subtype labelsS × ((RetainedBox full m Jsize × (R₀ → G)) × (R₀ → JetIndex d (jetOrder m)))
    ∃ g y, Four (relabelGroup g S) D heightLoss m y ∧
    LocalizedLetters D E target power (K+1) Cside C S g
      y σ.toRingHom state
      (fun z => (singleJointChart labelsS full m Jsize (jetOrder m) repl w (fun _ => χ) ζ divisionQ row col scale labels z).map (eval node))
      H (d^(2*r)*full.card) (m^(2*r)) (gridS (2*r) m) := by
  intro repl site R P P₁ full Jsize H labelsS node w M h₀ hside V hVM hh hM hV jets four
  let left := fun (_ : R₀) u => (op u).map (chartSubstitution row col scale labels)
  have he (b : R₀) (u : BoundedFrequency d m) :
      (left b u).map (eval node) = (op u).map (eval site) := by
    ext i j : 1
    exact signedSite_eval row col scale labels x (op u i j)
  refine chosenPhysicalModels e row col f a σ U n hn Ω hτ hU x act σ₀ ζ χ
    hζ hroot hχ hval left scale labels repl hk S hindex idx ℓ hℓ hl hs hn' ha hside V hVM hh hM hV ?_ four ?_
  · intro b u
    rw [he b u]
    exact jets u
  · intro b u
    rw [he b u]
    exact chosenGridFeeEval (smoothR_pos m) T (lift u) perm (bad u) (hbad u) ht (hlift u) hd hc (op u) site σ.toRingHom

#print axioms chosenCorrectedModels
end Q484.CompareFull.Split

