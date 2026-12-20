import Q484.SingleCrystal.WindowActual
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Q484.Geometry
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.MovingCompare
open scoped Classical
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {k : ℕ}
local notation "Wrd" => FrameWord I (PairIndex I)

open Q484.Smooth Q484.Tensor Q484.Compression Q484.Readout
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
def WindowPhysicalInput [Fintype I] (K : Type) [Field K] [NumberField K] (e₀ : ℤ) {d : ℕ}
    (h' : Fin d ≃ Col I (PairIndex I))
    (u v₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (mark : MarkIndex I (PairIndex I) → ℂ)
    (e : Fin k → Col I (PairIndex I))
    (initial : Set ((Fin k → Col I (PairIndex I)) → ℤ))
    (b : ℕ) (j q : ℕ → ℕ) (P : ℕ → Finset ℕ)
    [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (hd : ∀ r, ∀ l : ↥(P r), l.val ∣ (Q484.Main.sampledIndex
      (stageSystem (tensorPower k (rawFrame u v₀ mark)) initial (d^k) (level b (d^k)) (cutoff b) r (j r))
      (P r) (q r))^k) : Prop :=
  let a := 1/(b:ℝ)
  ∀ Result : Prop, (∀ (cross : Cross I (PairIndex I) ℂ)
    (C₀ z : ℝ) (d₀ exponent cc : ℕ)
    (hd₀ : 2 ≤ d₀) (hde : d₀ ≤ exponent+135) (he : 3*(10*z)+4 ≤ ((exponent+135:ℕ):ℝ)) (hz : 2*((k:ℝ)+65) ≤ z) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z) 
    (fieldPower : ℕ)
    {L : Type} [Field L] [Algebra K L] [IsAlgClosure K L]
    (M : ℕ → IntermediateField K L)
    (hM : ∀ t, FiniteDimensional K (M t)) (hn : ∀ t, Normal K (M t))
    (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    [GrpObj B₀] [IsCommMonObj B₀] (R : schemePoints G (Over.mk (𝟙 (Spec (.of K))))),
    letI : ∀ t, FiniteDimensional K (M t) := hM
    letI : ∀ t, Normal K (M t) := hn
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
    letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
    letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
    letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
    let x := tensorPower k (rawFrame u v₀ mark)
    let F := fun r => stageSystem x initial (d^k) (level b (d^k)) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ [∀ r, NeZero (N r)]
      (cost : ∀ (m : ℕ → ℕ) (d' : ℕ),
        Tendsto m atTop atTop → (∀ t, N t ≤ m t ^ d') →
        ∃ C : ℝ, ∀ᶠ t in atTop, 0 < m t ∧ C ≤ (m t : ℝ) ∧
          (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
            C * ((m t ^ d' : ℕ) : ℝ) ^ (fieldPower + 1) ∧
          Real.logb 2 (Module.finrank ℚ (M t) : ℝ) +
          Real.logb 2 |(NumberField.discr (M t) : ℝ)| / (Module.finrank ℚ (M t) : ℝ) ≤
          ((2 * (d' * (fieldPower + 1) + 1) : ℕ) : ℝ) * Real.logb 2 (m t : ℝ))
      (fw : ∀ r, Q484.Local.complexBallApproximation (M r))
      (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
      (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R),
    ∀ (valid : (∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t)) →
      (∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t)) →
      (∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)) → Prop),
      CurveBases G B B₀ I k e₀ R (fun t => ↥(M t)) N Q hQ P hd valid →
      (∀ (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
         (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
         (c : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
      valid β₀ β c →
      ∀ (C : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Wrd k → ZMod l.val))
        (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (C r l)), ∀ᶠ r in atTop,
        ∀ [Nonempty (Fin ⌈X (Q484.Main.sampledIndex (F r) (P r) (q r))^3⌉₊)] (haux : q r ∣ N r)
          (z : ∀ l : ↥(P r), C r l →ₗ[ZMod l.val] W r l),
          let σ := wordRepresentation k (columnProduct (columnLinear (N r) _ (Q r) (hQ r)
            (fun g : M r ≃ₐ[K] M r => smul_extendPoints g R) (c r)) (doublePure (N r) (β₀ r) (β r)))
          let m := Q484.Main.sampledIndex (F r) (P r) (q r)
          let event := fun g : M r ≃ₐ[K] M r =>
            complementEvent (W r) (C r) (h r) (fun l => reduceRepresentation (hd r l) σ)
              (Q484.Scales.count b r (j r)) g z
          Nonempty (ActualColumnImage I k e₀ (P r) (hd r) σ) →
          (badSet event).Nonempty →
          0 < Q484.Scales.count b r (j r) ∧
          0 < window b r (j r) ∧ (∀ l ∈ P r, window b r (j r) ≤ l) ∧
          WindowLetters h' u v₀ mark cross a C₀ d₀ exponent cc m (degree b r (j r))
            (samplingSubgroup e (P r) haux (hd r) (fun l => pulledGraph (h r l) (z l))) σ event) →
      Result) → Result

theorem WindowPhysicalInput.model [Fintype I] (K : Type) [Field K] [NumberField K] (e₀ : ℤ) {d : ℕ}
    (h' : Fin d ≃ Col I (PairIndex I))
    (u v₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (mark : MarkIndex I (PairIndex I) → ℂ)
    (e : Fin k → Col I (PairIndex I))
    (initial : Set ((Fin k → Col I (PairIndex I)) → ℤ))
    (b : ℕ) (j q : ℕ → ℕ) (P : ℕ → Finset ℕ)
    [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (hd : ∀ r, ∀ l : ↥(P r), l.val ∣ (Q484.Main.sampledIndex
      (stageSystem (tensorPower k (rawFrame u v₀ mark)) initial (d^k) (level b (d^k)) (cutoff b) r (j r))
      (P r) (q r))^k)
    {p : ℕ} (hb : 0 < b) (hu : u.det ≠ 0) (hv : v₀.det ≠ 0)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (tensorPower k (rawFrame u v₀ mark))
      initial k p b (d^k) r (j r) (q r) (P r))
    (hk : 2 ≤ k) (hchoose : b = 100*(d^k)*k) :
    let x := tensorPower k (rawFrame u v₀ mark)
    let F := fun r => stageSystem x initial (d^k) (level b (d^k)) (cutoff b) r (j r)
    let m := fun r => Q484.Main.sampledIndex (F r) (P r) (q r)
    Tendsto m atTop atTop →
    WindowPhysicalInput K e₀ h' u v₀ mark e initial b j q P hd →
    WindowModelInput e₀ e x initial k b (d^k) j q P hd := by
  intro x F m hm data
  apply data
  intro cross C₀ z d₀ exponent cc hd₀ hde he hz hz' fieldPower L _ _ _ M hM hn G B B₀ _ _ _ _ _ _ R
  letI : ∀ t, FiniteDimensional K (M t) := hM
  letI : ∀ t, Normal K (M t) := hn
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  intro x' F' N W inst cost fw Q hQ valid bases nodes
  exact WindowModelInput.of_letters e₀ h' u v₀ hu hv mark cross hb hs hk
    (a:=1/(b:ℝ)) (by positivity) hchoose rfl C₀ z d₀ exponent cc hd₀ hde he hz hz' fieldPower
    M hM hn G B B₀ R hd hm cost fw Q hQ valid bases nodes

#print axioms WindowPhysicalInput.model
end Q484.SingleCrystal
