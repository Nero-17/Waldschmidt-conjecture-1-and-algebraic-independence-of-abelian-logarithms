import Q484.HeightFull.ChosenGridDirection
import Q484.HeightFull.RankStopSampleMatrix
import Q484.HeightFull.RankStopSampleEq
import Q484.HeightFull.ChosenJointLeftSample
namespace Q484.Height.ComplexFactor
open Q484.Crystal Q484.Smooth MarkedProjection Filter
open Q484.Main Q484.Stopping Q484.General Q484.OneEquation Q484.MovingCompare Q484.QuantTheta
open Q484.Readout Q484.FourierCut Q484.Compression Q484.Corners
open scoped Classical Matrix
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency true
open Q484.Scales Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology Q484.HeightGrid Q484.Criterion

set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance sampleLeftLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
theorem rankStopSampleLeft {d k : ℕ} {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ) (u : ℂ)
    (E₀ : EllipticChart (Labels (upperMarks (I:=I)))) :

    let e := (modeColumns I).trans idx.symm
    let P₀ := fullPeriods idx.symm Ω b γ
    let s := columnFlip ∘ idx
    let w := markNormalized (fun p : PairIndex I => p.val.1) (fun p => p.val.2) 1 1 Ω.adjugate
      (fun i => (twistV Ω b i 0, twistV Ω b i 1)) (-γ + 0) 0 0
    let M₀ := jetSymbol (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₀ s)
    ∃ V : Matrix (Fin d) (Fin d) ℂ, V * M₀ = 1 ∧
      ∀ᶠ m : ℕ in atTop, 1 ≤ (m:ℝ) ∧
      (∀ i j, ‖M₀ i j‖ ≤ (m:ℝ)) ∧ (∀ i j, ‖V i j‖ ≤ (m:ℝ)) ∧
      ∀ [NeZero (m^k)] {F : Set ((Fin k → Col I (PairIndex I)) → ℤ)} {P : Finset ℕ}
        [∀ l : ↥P, Fact l.val.Prime] {p n q₀ : ℕ}
        (sel : m = sampledIndex F P q₀ ∧ ConditionedAt (fun _ : Fin k => Col.scalar)
          (fun x => ∏ t, w (x t)) F P p k n q₀)
        (hq : q₀ ∣ m^k) (hd : ∀ l : ↥P, l.val ∣ m^k)
        (B : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin k → Col I (PairIndex I)) → ZMod l.val))
        (compl : ∀ l, IsCompl (reducedEquationLattice l.val F) (B l))
        (E : Type) [Field E] (σ : E →+* ℂ),
        let ix := Equiv.arrowCongr (Equiv.refl (Fin k)) idx
        let S := samplingSubgroup (fun _ : Fin k => Col.scalar) P hq hd B
        let S' := S.map (permute ix (m^k)).toAddMonoidHom
        S'.index = m ∧ (∀ [Fintype S'], sampledBounds
          (globalFullTransform (fun _ : Fin k => M₀) (fun x => σ (pureCoordinates k (Q484.HeightGrid.direction I (PairIndex I) E) (idx ∘ x)))) m k (m^k) S') ∧
        ∀ {K β : Type} [Field K] [Algebra K E],



        ∀ (ζ : E) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k)))
        (g₂ : K) (Y : ∀ i, (Labels (upperMarks (I:=I))) i → K) (h₂ : σ (algebraMap K E g₂) = E₀.g₂)
        (hY : ∀ i j, σ (algebraMap K E (Y i j)) = E₀.Y (E₀.q i j))
        (ok : (Multiplicative (Fin d → ZMod (m^k))) → Prop) (v : (Multiplicative (Fin d → ZMod (m^k))) → Values (F := E) (Labels (upperMarks (I:=I))))
        (q : BoundedFrequency d m → MvPolynomial (Unit × MarkedProjection.P (Labels (upperMarks (I:=I)))) K)
        (bad : Finset (Multiplicative (Fin d → ZMod (m^k)))) (b₀ v₀ : ℕ) (hm : 1 ≤ m) (hr : 2^40 ≤ smoothR m) (hb : max 50 (40+v₀)+1 ≤ b₀)
        {ρ V : ℝ}
        (X₀ : Set (Fin d → ℂ))
        (hX : ∀ x ∉ bad, ∀ z ∈ Metric.closedBall
          (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) ρ, z ∈ X₀),
        let Z := periodForms e P₀ s
        let M := fun _ : Fin k => M₀
        let W := fun i => frameW g₂ Y (standardFrame (L := K) e i)
        let point := fun x => MarkedProjection.point (ok x) (v x)
        let denom := MarkedProjection.denom (Labels (upperMarks (I:=I)))
        let b := Z.chart E₀
        (∀ x, ok x → GridValues σ (v x) Z E₀
          (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
        (0 < ρ) →
        (∀ j, AnalyticOnNhd ℂ (fun z => b z j) X₀) →
        (bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k)))) →
        (∀ x ∉ bad, ok x) →
        (1 ≤ V) →
        (∀ r i, (jetOrder m : ℝ)*‖symbolDirections (M r) i‖ ≤ ρ*V) →
        (V ≤ (2:ℝ)^(smoothR m ^ v₀ : ℝ)) →
        (∀ u x, x ∈ X₀ → ‖eval (b x) (MvPolynomial.map (σ.comp (algebraMap K E)) (q u)) -
          Complex.exp (sourceModeLinear u x)‖ ≤ (1/2:ℝ)^⌈(m:ℝ)*smoothR m^b₀⌉₊) →
        let values := fun u y => jetAtPoint denom W q (point y) u
        let raw := fun u => productJet (jetOrder m) (values u)
        let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
        (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ∧
        ∀ (χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Eˣ), (∀ x y, (χ x y : E) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
          ∀ (r : (Fin k × β)) (w : BoundedFrequency d m),
          ∃ L E : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ℂ, (raw w).map σ =
            frequencyIdeal σ (fun _ => χ) divisionQ divisionQ_bijective
              (fun t => M t.1) (jetOrder m) r w + L + E ∧
            L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  intro e P₀ s w M₀
  have hP : IsUnit P₀.det := by
    unfold P₀ fullPeriods
    apply analytic_unit
    rw [hΩ]
    exact isUnit_iff_ne_zero.mpr tau_ne
  have result := rankStopSampleMatrix (k:=k) idx Ω hΩ b γ u
    (fun i j => E₀.ζ (E₀.q i j)) E₀.q w (rankStopSampleEq idx Ω b γ u)
  let V := result.choose
  have ev := result.choose_spec.2
  refine ⟨V,result.choose_spec.1,?_⟩
  filter_upwards [ev] with m hm
  refine ⟨hm.1,hm.2.1,hm.2.2.1,?_⟩
  intro nz F P' fact p n q₀ sel hq hd B compl E _ σ ix S S'
  have pair := hm.2.2.2 sel hq hd B compl E σ
  have axis : (fun x => σ (orbitAxis idx E k x)) =
      (fun x => σ (pureCoordinates k (Q484.HeightGrid.direction I (PairIndex I) E) (idx ∘ x))) := by
    funext x
    rw [orbitAxis_map, orbitAxis_values]
    unfold pureCoordinates
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Function.comp_apply]
    cases hi : idx (x i) <;> simp [twistAxis, Q484.HeightGrid.direction, rawFrame, Matrix.one_apply, apply_ite]
  have hsample := pair.2
  rw [axis] at hsample
  refine ⟨pair.1,hsample,?_⟩
  intro K β _ _ ζ hζ g₂ Y h₂ hY ok v q bad b₀ v₀ hm' hr hb ρ V' X₀ hX
  exact chosenJointLeftSample (k:=k) (β:=β) (V:=V') σ ζ hζ E₀ e P₀ s hP g₂ Y h₂ hY ok v q bad b₀ v₀ hm' hr hb X₀ hX
#print axioms rankStopSampleLeft
end Q484.Height.ComplexFactor




