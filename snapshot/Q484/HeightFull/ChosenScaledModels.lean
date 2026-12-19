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


theorem chosenScaledModels [NumberField F]  [Nonempty β]
    {D E heightLoss : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}

    {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (s n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    {L : ℕ} (x : MarkParam I J → Fin L)
    (act : CoordinateAut (Col I J) (m^(2*r)))
    (σ₀ : F →+* ℂ) (ζ : F) (χ : G → G →* Fˣ)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*r)))) (hroot : ζ ^ (m^(2*r)) = 1)
    (hχ : Function.Injective χ)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (op : BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial (MarkParam I J) F))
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
    let repl := fun (_ : R₀) u => eraseRows (bad u) (op u) * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial (MarkParam I J) F) + (lift u).map MvPolynomial.C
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
    let M := s • ((markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ).submatrix e e)ᵀ
    let h₀ := fun j => eval node (w j)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^Cside →
    ∀ V : Matrix (Fin d) (Fin d) ℂ, V * M = 1 →
    (∀ i, ‖σ (h₀ i)‖ ≤ (m:ℝ)^power) →
    (∀ i j, ‖M i j‖ ≤ (m:ℝ)^power) → (∀ i j, ‖V i j‖ ≤ (m:ℝ)^power) →
    (∀ (u : BoundedFrequency d m),
      ∃ (z : G → (Fin d → ℕ) → F) (chart cut : Finset G)
        (S : Set (Fin d → ℝ)) (η : ℝ) (H bits : ℕ) (p : (Fin d → ℂ) → ℂ),
      (op u).map (eval node) = shiftedJet (jetIndices d (jetOrder m)) (globalJetOrder G d (jetOrder m)) 1 z ∧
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
      (fun z => (modelReplacement labelsS full m Jsize (jetOrder m) repl w (fun _ => χ) ζ divisionQ z).map (eval node))
      H (d^(2*r)*full.card) (m^(2*r)) (gridS (2*r) m) := by
  intro repl R P P₁ full Jsize H labelsS node w M h₀ hside V hVM hh hM hV jets four
  have model : LocalModel D E target power K Cside C (orbitGridUnit e act)
      (globalFullTransform (fun _ : Fin (2*r) => M) (fun j => σ (h₀ j))) σ.toRingHom divisionQ (fun _ => χ) h₀ ζ
      (fun _ u => (op u).map (eval node)) := by
    obtain ⟨κ,hκ,phases⟩ := divisionFrequencies (α := Fin (2*r)) («β» := Fin ⌈(X m)^3⌉₊) σ₀ ζ hζ hroot χ hval σ.toRingHom (orbitGridUnit e act)
    refine Q484.Mixed.Split.model_of_signed D E target power K Cside C (orbitGridUnit e act) _
      σ.toRingHom divisionQ (fun _ => χ) h₀ ζ (fun b u => (op u).map (eval node))
      κ (fun _ => M) (fun _ => V) (fun _ => hχ) hκ (fun _ => hVM) rfl hh (fun _ => hM) (fun _ => hV)
      ℓ (2*d+2) hl hs hn' ha hside (fun _ y => (orbitGridUnit e act).val.mulVec y.toAdd)
      (fun b => (phases b).1) (fun b => (phases b).2.2) ?_
    intro b u
    obtain ⟨z,chart,cut,S,η,H,bits,p,he,hc,ht,hjet,hε,hW,htube,hg⟩ := jets u
    exact orbitGridBox σ.toRingHom e act M V hVM hl (Nat.floor_pos.mpr hs) hn' hℓ
      (Equiv.refl G) (fun y => residuePoint y.toAdd) (fun _ => rfl)
      ((op u).map (eval node)) z he chart cut (keep := fun y => y ∉ chart) hc ht p hjet hε hW
      (fun _ h => h) htube hg
  
  
  have changed := model.perturb (K₁:=1) (fun b u => (repl b u).map (eval node))
    (fun b u => chosenGridFeeEval (smoothR_pos m) T (lift u) perm (bad u) (hbad u) ht (hlift u) hd hc (op u) node σ.toRingHom)
  refine ⟨orbitGridUnit e act,_,four _,?_⟩
  refine changed.localizedOfEq hk S hindex idx divisionQ_bijective (fun _ => hχ) _ ?_
  intro z
  exact modelReplacement_eval labelsS full m Jsize (jetOrder m) repl w (fun _ => χ) ζ divisionQ node z

#print axioms chosenScaledModels
end Q484.CompareFull.Split

