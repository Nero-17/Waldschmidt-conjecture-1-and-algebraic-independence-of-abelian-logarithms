import Q484.HeightFull.RankStopActualLeft
namespace Q484.Height.ComplexFactor
open Q484.Crystal Q484.Smooth MarkedProjection Filter
open Q484.Main Q484.Stopping Q484.General Q484.OneEquation Q484.MovingCompare Q484.QuantTheta
open Q484.Readout Q484.FourierCut Q484.Compression Q484.Corners
open scoped Classical Matrix
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
open Q484.Scales Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology Q484.HeightGrid Q484.Criterion

set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance towerLeftLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
open Q484.CompareFull.Split Q484.NodeVary Q484.Signed Q484.Local Q484.TraceNext Q484.Quant Q484.TraceFull Q484.Upper Q484.Tensor Q484.Spectral
section
variable {d k m : ℕ} [NeZero (m^k)] {β F : Type} [Field F]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "A₀" => JetIndex d (jetOrder m) × G

theorem rankStopTowerRows (M₀ : Matrix (Fin d) (Fin d) ℂ)
    (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)))
    (χ : G → G →* Fˣ) (hχ : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (hr : 2^40 ≤ smoothR m)
    (values : BoundedFrequency d m → G → (Fin d → ℕ) → F)
    (bad : BoundedFrequency d m → Finset G)
    (hcard : ∀ u, (bad u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card G)
    (hrow : ∀ u, ∀ y ∉ bad u, ∀ j, (∑ i, j i) < jetOrder m →
      ‖τ (values u y j) - hpMode M₀ u y.toAdd j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ)))) :
    let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card G / ⌊smoothR m⌋₊^40)
    (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (A₀) ∧
    ∀ (r : Fin k × β) (w : BoundedFrequency d m),
      ∃ L E : Matrix A₀ A₀ ℂ, (productJet (jetOrder m) (values w)).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun _ => M₀) (jetOrder m) r w + L + E ∧
        L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  intro deleted
  have h₁ : 1 ≤ smoothR m := le_trans (by norm_num) hr
  constructor
  · have h₃₁ : (deleted:ℝ)*smoothR m^31 ≤ Fintype.card (A₀) := by
      rw [Fintype.card_prod]
      exact Q484.ReceivingFull.chosen_deleted_alpha _ _ hr
    rw [one_mul,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h₁ (by decide : 30 ≤ 31)) (Nat.cast_nonneg _)).trans h₃₁)
  · exact hpLeftRows (β:=β) (m:=m) (J:=jetOrder m) (deleted:=deleted)
      (ε:=(2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ)))) (fun _ : Fin k => M₀) τ ζ hζ
      (fun u y => values u.2 (Multiplicative.ofAdd y)) (fun _ u => bad u)
      (by positivity) (fun _ u => Nat.mul_le_mul_left _
        ((Nat.le_div_iff_mul_le (pow_pos (Nat.floor_pos.mpr h₁) _)).mpr (hcard u)))
      (fun _ u => hrow u) χ hχ
end

theorem rankStopTowerLeft {d k : ℕ} {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I)) (E₀ : EllipticChart (Labels (upperMarks (I:=I))))
    (e : AnalyticIndex (Labels (upperMarks (I:=I))) ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool)
    (M₀ : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) [NeZero (m^k)]
    (S' : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
    (left : actualLeftData idx E₀ e P₀ s M₀ m S')
    {E K β : Type} [Field E] [Field K] [Algebra K E] (σ : E →+* ℂ)
 (ζ : E) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k)))
        (g₂ : K) (Y : ∀ i, (Labels (upperMarks (I:=I))) i → K) (h₂ : σ (algebraMap K E g₂) = E₀.g₂)
        (hY : ∀ i j, σ (algebraMap K E (Y i j)) = E₀.Y (E₀.q i j))
        (ok : (Multiplicative (Fin d → ZMod (m^k))) → Prop) (v : (Multiplicative (Fin d → ZMod (m^k))) → Values (F := E) (Labels (upperMarks (I:=I))))
        (q : BoundedFrequency d m → MvPolynomial (Unit × MarkedProjection.P (Labels (upperMarks (I:=I)))) K)
        (bad : Finset (Multiplicative (Fin d → ZMod (m^k)))) (b₀ v₀ : ℕ) (hm : 1 ≤ m) (hr : 2^40 ≤ smoothR m) (hb : max 50 (40+v₀)+1 ≤ b₀)
        {ρ V : ℝ}
        (X₀ : Set (Fin d → ℂ))
        (hX : ∀ x ∉ bad, ∀ z ∈ Metric.closedBall
          (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) ρ, z ∈ X₀) :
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
        ∀ (entries : BoundedFrequency d m → Multiplicative (Fin d → ZMod (m^k)) → (Fin d → ℕ) → E),
        (∀ u y, ok y → ∀ j, (∑ i, j i) < jetOrder m →
          entries u y j = orbitBaseJet denom (point y) (mixedJetPoly W q u j)) →
        let values := fun u y j => if ok y then entries u y j else 0
        let raw := fun u => productJet (jetOrder m) (values u)
        let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
        (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ∧
        ∀ (χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Eˣ), (∀ x y, (χ x y : E) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
          ∀ (rr : (Fin k × β)) (w : BoundedFrequency d m),
          ∃ L E : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ℂ, (raw w).map σ =
            frequencyIdeal σ (fun _ => χ) divisionQ divisionQ_bijective
              (fun t => M t.1) (jetOrder m) rr w + L + E ∧
            L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  intro Z M W point denom b hval hρ hana hcard hgood hV hv herr hsmall entries agree values raw deleted
  have res := (left E σ).2.2 (K:=K) (β:=β) ζ hζ g₂ Y h₂ hY ok v q bad b₀ v₀ hm hr hb X₀ hX
    hval hρ hana hcard hgood hV hv herr hsmall
  refine ⟨res.1,?_⟩
  intro χ hχ rr w
  have eq : raw w = productJet (jetOrder m) (fun y => jetAtPoint denom W q (point y) w) := by
    ext i j
    simp only [raw, productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
    split
    · have hj := (Finset.sum_le_sum (s:=Finset.univ)
        (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans_lt i.1.property
      by_cases h : ok j.2
      · rw [jetAtPoint_on denom W q (point j.2) ((valid (ok j.2) (v j.2)).mpr h)]
        simpa only [values, if_pos h] using agree w j.2 h (i.1.val - j.1.val) hj
      · have hn : ¬ ∀ t, point j.2 t (denom t) ≠ 0 := mt (valid (ok j.2) (v j.2)).mp h
        simp only [values, if_neg h, Pi.zero_apply, jetAtPoint, if_neg hn]
    · rfl
  rw [eq]
  exact res.2 χ hχ rr w

#print axioms rankStopTowerLeft
#print axioms rankStopTowerRows
end Q484.Height.ComplexFactor
