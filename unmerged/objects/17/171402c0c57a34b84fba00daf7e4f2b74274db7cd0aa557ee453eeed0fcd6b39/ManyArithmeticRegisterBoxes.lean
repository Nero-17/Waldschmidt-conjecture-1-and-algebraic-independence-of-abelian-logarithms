import Q484.SignedFull.SplitActualPhase
import Q484.ChartPhysical.DivisionGridBox
import Q484.CrystalFull.ManyArithmeticRegisterJet
import Q484.CrystalFull.ManyArithmeticRegisterShift
namespace Q484.CrystalFull
open Q484.Crystal Q484.JointCrystal Q484.Signed.Direct Q484.Criterion Q484.Tensor Q484.Readout
open Q484.Mixed Q484.Smooth Q484.Arch Q484.Local Matrix
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Spectral Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.CompareFull Q484.CompareFull.Split
open scoped Classical
set_option maxHeartbeats 7600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
variable {F : Type} [Field F] [NumberField F]
open Q484.ChartPhysical Q484.FourierCut
variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "A₀" => (JetIndex d (jetOrder m) × G)

theorem many_arithmetic_register_boxes [Nonempty Copies]
    {ι I J₀ C₀ : Type} [DecidableEq (Col I J₀)] [Fintype ι] [Fintype I] [Fintype J₀]
    [Fintype C₀] [Fintype (Col I J₀)] {L : ℕ}
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ₀ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin d ≃ Col I J₀)
    (x : FinalParam I J₀ C₀ → Fin L)
    (c : ι → C₀) (hc : ∀ i, c i = (label i).elim curve (fun _ => u₀))
    (A : C₀ → Polynomial F) (z : R₀ → G → ι × Fin 3 → F)
    (Q : R₀ → BoundedFrequency d m → MvPolynomial (ι × Fin 3) F)
    {D E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ) (φ : F →+* ℂ)
    (σ : F →+* ℂ) (χ : G → G →* Fˣ)
    (h₀ : (Fin k → Fin d) → F) (ζ : F)
    (hk : 0 < k) (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) (hindex : S.index = m)
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × Copies × Fin d)
    (M V : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hχ : Function.Injective χ)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (hVM : ∀ t, V t * M t = 1)
    (hdir : globalFullTransform M (fun i => φ (h₀ i)) = direction)
    (hh : ∀ i, ‖φ (h₀ i)‖ ≤ (m:ℝ)^power)
    (hM : ∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power)
    (hV : ∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power)
    (ℓ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k) (ha : (2:ℝ)^30 * (2*d+2:ℕ) ≤ K)
    (hm : ℓ ≤ m^2) :
    let marks := fun i => gridNode ℂ (x (.inl i))
    let U := shiftedFrame (fun j => x (.inr j))
    let T := fun r y => jetPointFamily (φ ∘ z r y) (fun i => φ ((A (c i)).eval 0)/2)
      (fun i j => U (c i) *ᵥ finalSourceVector n₀ marks (label i) (e j))
    let node := fun i => ((x i).val:F) + (finalJetOffset L i:F)
    let new := fun r u => productJet (jetOrder m) (fun y j => finalJetPolynomial curve u₀ n₀ row col
      χ₀ q₀ label e (fun i => (A (c i)).eval 0/2) (z r y) (Q r u) j)
    let R := smoothR m
    let P := (m:ℝ)*D^(2*exponent d k)
    let point := fun y : G => Q484.FourierCut.gridPoint (residuePoint (g.val.mulVec y.toAdd))
    (3 * (ℓ * ⌊R⌋₊ ^ 40) : ℕ) ≤ P*R^Cside →
    (∀ r u, ∃ (chart cut : Finset G) (Ω : Set (Fin d → ℝ)) (η : ℝ) (H bits : ℕ) (f : (Fin d → ℂ) → ℂ),
      chart.card * ⌊R⌋₊^40 ≤ Fintype.card G ∧ cut.card * ⌊R⌋₊^40 ≤ Fintype.card G ∧
      retainedJets Ω η ℓ H bits (jetOrder m) (symbolDirections (M r.1)) f ∧
      (Fintype.card A₀:ℝ)*(1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*R^(target.elim 2 (fun t => max (E+3) t + 4)))) ∧
      (2*(m:ℝ)^2+1)^d * 2^H ≤ (2:ℝ)^(P*R^C) ∧
      (∀ y ∉ cut, 3 * η ≤ Metric.infDist (point y) Ωᶜ) ∧
      ∀ y ∉ chart, 3 * η ≤ Metric.infDist (point y) Ωᶜ → ∀ j : Fin d → ℕ, (∑ t, j t) ≤ jetOrder m →
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm j)
          (MvPolynomial.aeval (T r y) (MvPolynomial.map φ (Q r u))) =
        holoMultiDeriv (symbolDirections (M r.1)) j f (fun i => (point y i : ℂ)) / ∏ i, ((j i).factorial : ℂ)) →
    let P₁ := ↥((fullSelectionIndices (Fin k) (Copies × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → Copies)
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^k)) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin (k*(⌈(X m)^3⌉₊*d)) → Fin (m^k))))
    let labels := allowedLabels Copies (S : Set ((Fin k → Fin d) → ZMod (m^k)))
    let state := Subtype labels × ((RetainedBox full m J × (R₀ → G)) × (R₀ → JetIndex d (jetOrder m)))
    let w := fun i => (MvPolynomial.C (h₀ i) : MvPolynomial (FinalParam I J₀ C₀) F)
    Q484.CompareFull.Split.LocalizedLetters D E target power K Cside C S g direction φ state
      (fun a => (modelReplacement labels full m J (jetOrder m) new w (fun _ => χ) ζ divisionQ a).map (MvPolynomial.eval node))
      H (d^k*full.card) (m^k) (gridS k m) := by
  intro marks U T node new R P point hside rows P₁ full J H labels state w
  obtain ⟨κ,hκ,phases⟩ := divisionFrequencies (α := Fin k) (β := Fin ⌈(X m)^3⌉₊) σ ζ hζ hroot χ hval φ g
  have model : Q484.CompareFull.Split.LocalModel D E target power K Cside C g direction φ
      divisionQ (fun _ => χ) h₀ ζ (fun r u => (new r u).map (MvPolynomial.eval node)) := by
    refine Q484.Mixed.Split.model_of_signed D E target power K Cside C g direction φ divisionQ (fun _ => χ)
      h₀ ζ _ κ M V (fun _ => hχ) hκ hVM hdir hh hM hV ℓ (2*d+2) hl hs hn ha hside
      (fun _ y => g.val.mulVec y.toAdd) (fun r => (phases r).1) (fun r => (phases r).2.2) ?_
    intro r u
    obtain ⟨chart,cut,Ω,η,H₁,bits,f,hchart,hcut,hjet,hε,hW,htube,hgood⟩ := rows r u
    have ev := many_arithmetic_register_jet φ (jetOrder m) curve u₀ n₀ row col χ₀ q₀ label e x c hc A (z r) (Q r u)
    dsimp only at ev
    dsimp only [new,node]
    rw [ev]
    let coef := fun y j => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm j)
      (MvPolynomial.aeval (T r y) (MvPolynomial.map φ (Q r u)))
    exact divisionGridBox (RingHom.id ℂ) g (M r.1) (V r.1) (hVM r.1) hl (Nat.floor_pos.mpr hs) hn hm
      (Equiv.refl _) (Equiv.refl _) (fun y => residuePoint (g.val.mulVec y.toAdd)) (fun _ => rfl)
      (productJet (jetOrder m) coef) coef rfl chart cut (keep := fun y => y ∉ chart) hchart hcut
      f hjet hε hW (fun _ h => h) htube hgood
  refine model.localizedOfEq hk S hindex idx divisionQ_bijective (fun _ => hχ) _ ?_
  intro a
  have he := modelReplacement_eval labels full m J (jetOrder m) new w (fun _ => χ) ζ divisionQ node a
  have hw : (fun i => MvPolynomial.eval node (w i)) = h₀ := by funext i; simp [w]
  rw [hw] at he
  exact he

#print axioms many_arithmetic_register_boxes
end Q484.CrystalFull

