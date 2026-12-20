import Q484.SingleCrystal.WindowRawRows
import Q484.SingleCrystal.WindowPhysicalInput
import Q484.SingleCrystal.CurveWindowInput
import Q484.NodeVary.StoppingScales
namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {I K : Type} [LinearOrder I] [Fintype I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

def CurveChosenStationInput (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I J → ℂ) : Prop :=
  ∀ (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (a : MarkIndex I J ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
    let k := 2 * degreeBound p
    let d := Fintype.card (FrameWord I J k)
    let w := tensorPower k x
    let e : FrameWord I J k := fun _ => .scalar
    let G := symmetryForms (Col I J) k
    let b := 100*d*k
    2 ≤ k → 0 < b → d = (Fintype.card (Col I J))^k →
    ∃ l : ℕ, l.Prime ∧
      ∀ (j q : ℕ → ℕ) (S : ℕ → Finset ℕ),
        Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop →
        Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, DenseSelectedAt e w G k l b d r (j r) (q r) (S r)) →
        (∀ᶠ r in atTop, S r = Q484.Main.primeWindowSet (window b r (j r))) →
        Tendsto (fun r => window b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, ∀ l ∈ S r, window b r (j r) ≤ l) →
        let F := fun r => stageSystem w G d (level b d) (cutoff b) r (j r)
        let m := fun r => Q484.Main.sampledIndex (F r) (S r) (q r)
        let N := fun r => (m r)^k
        PaperScale m (fun r => degree b r (j r)) →
        (∀ᶠ r in atTop, degree b r (j r) ≤ (∏ t ∈ S r, t) ∧
          Q484.Main.stageSize d (level b d r) (j r) ≤ m r ∧
          m r ≤ 2 * Q484.Main.stageSize d (level b d r) (j r) ∧ ¬ l ∣ m r) →
        ∀ [∀ r, ∀ t : ↥(S r), Fact t.val.Prime] [∀ r, NeZero (N r)],
        ∀ (hdv : ∀ r, ∀ t : ↥(S r), t.val ∣ N r),
        Q484.SingleCrystal.WindowModelInput e₀ e w G k b d j q S hdv ∧
        ∃ D : ℕ, 0 < D ∧ ∀ᶠ r in atTop,
          prevBits b r (j r) ≤ (m r)^3 →
          ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
          ∀ h : ∀ i, a i < (m r)^D,
          ∃ (c : Node I J ((m r)^D) → Cross I J ℂ) (c₀ z : Cross I J K),
            Q484.SingleCrystal.StationAt (equationSpace ℂ (F r)) (frameForm (coeff p))
              (physicalJet k U c (gridValue p) (fun i => ⟨a i,h i⟩)) (m r)
              (receivingJet p mp B c₀ z (fun i => ⟨a i,h i⟩) =
                Q484.Readout.pureCoordinates k (jetDirection I J K))

theorem CurveChosenStationInput.window {e₀ : ℤ} {mp : MarkIndex I J → K}
    {B : Matrix (Fin 2) (Fin 2) K} {U : Matrix (Fin 2) (Fin 2) ℂ} {x : Col I J → ℂ}
    (data : CurveChosenStationInput e₀ mp B U x) : CurveStationWindow e₀ mp B U x := by
  intro p a ha k d w e G
  let b := 100*d*k
  have hk : 2 ≤ k := by unfold k degreeBound; omega
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨e⟩
  have hb : 0 < b := by unfold b; positivity
  have card : d = (Fintype.card (Col I J))^k := by
    change Fintype.card (Fin k → Col I J) = _
    rw [Fintype.card_fun,Fintype.card_fin]
  obtain ⟨l,hl,build⟩ := data p a ha hk hb card
  refine ⟨k,l,b,by omega,hl,hb,?_⟩
  intro j q S ht hdeg sel he hw lower N _ _ dvd
  obtain ⟨scale,_,bounds⟩ := Q484.NodeVary.stoppingScales (δ := 1) hb one_pos
    (by filter_upwards [he] with r hr; simp [hr]) sel
  obtain ⟨model,D,hD,rows⟩ := build j q S ht hdeg sel he hw lower scale bounds dvd
  refine ⟨model.models,D,hD,?_⟩
  have anchors := (selected_anchor a hD hb ht sel).2
  filter_upwards [rows,anchors] with r hr hanchor
  intro F m y hy
  obtain ⟨bits,⟨v,hv,close⟩,_⟩ := hanchor
  have bound (i) : a i < m^D := (hy i) ▸ (y i).isLt
  have eq : y = (fun i => ⟨a i,bound i⟩) := funext fun i => Fin.ext (hy i)
  rw [eq]
  exact hr bits v hv close bound

#print axioms CurveChosenStationInput.window

open NumberField
variable {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]

def CurveRawInput (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U : Matrix (Fin 2) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ)
    (mark : MarkIndex I J → ℂ) : Prop :=
  let x := rawFrame U V mark
  ∀ (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (a : MarkIndex I J ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
    let k := 2 * degreeBound p
    let d := (Fintype.card (Col I J))^k
    let w := tensorPower k x
    let e : FrameWord I J k := fun _ => .scalar
    let G := symmetryForms (Col I J) k
    let b := 100*d*k
    2 ≤ k → 0 < b →
    let l := prime
      ∀ (j q : ℕ → ℕ) (S : ℕ → Finset ℕ),
        Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop →
        Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, DenseSelectedAt e w G k l b d r (j r) (q r) (S r)) →
        (∀ᶠ r in atTop, S r = Q484.Main.primeWindowSet (window b r (j r))) →
        Tendsto (fun r => window b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, ∀ l ∈ S r, window b r (j r) ≤ l) →
        let F := fun r => stageSystem w G d (level b d) (cutoff b) r (j r)
        let m := fun r => Q484.Main.sampledIndex (F r) (S r) (q r)
        let N := fun r => (m r)^k
        PaperScale m (fun r => degree b r (j r)) →
        (∀ᶠ r in atTop, degree b r (j r) ≤ (∏ t ∈ S r, t) ∧
          Q484.Main.stageSize d (level b d r) (j r) ≤ m r ∧
          m r ≤ 2 * Q484.Main.stageSize d (level b d r) (j r) ∧ ¬ l ∣ m r) →
        ∀ [∀ r, ∀ t : ↥(S r), Fact t.val.Prime] [∀ r, NeZero (N r)],
        ∀ (hdv : ∀ r, ∀ t : ↥(S r), t.val ∣ N r),
        Q484.SingleCrystal.WindowPhysicalInput Base e₀ (Fintype.equivFin (Col I J)).symm
          U V mark e G b j q S hdv ∧
        ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
          0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
          prevBits b r (j r) ≤ (m r)^3 →
          ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
          ∀ h : ∀ i, a i < (m r)^D,
          ∃ (c : Node I J ((m r)^D) → Cross I J ℂ) (c₀ z : Cross I J K),
            WindowRawRows prime place k ef ep en nv cap β C D₀ cost
              (upperQ α (m r) (degree b r (j r)))
              p mp B U (F r) (m r) (fun i => ⟨a i,h i⟩) c c₀ z



theorem CurveRawInput.chosen {e₀ : ℤ} {mp : MarkIndex I J → K}
    {B : Matrix (Fin 2) (Fin 2) K} {U V : Matrix (Fin 2) (Fin 2) ℂ} {mark : MarkIndex I J → ℂ}
    (hu : U.det ≠ 0) (hv : V.det ≠ 0)
    (data : CurveRawInput prime place e₀ mp B U V mark) :
    CurveChosenStationInput e₀ mp B U (rawFrame U V mark) := by
  intro p a ha k d w e G b hk hb card
  have hb' : b = 100*d*k := rfl
  clear_value b
  clear_value d
  subst d
  subst b
  refine ⟨prime,Fact.out,?_⟩
  intro j q S ht hdeg sel he hw lower F m N scale bounds _ _ dvd
  obtain ⟨model,D,cost,α,β,C,D₀,ef,ep,en,nv,cap,hβ,hc,hD₀,hD,hα,ha',rows⟩ :=
    data p a ha hk hb j q S ht hdeg sel he hw lower scale bounds dvd
  refine ⟨?_,D,hD,?_⟩
  · exact Q484.SingleCrystal.WindowPhysicalInput.model Base e₀ (Fintype.equivFin (Col I J)).symm
      U V mark e G _ j q S dvd hb hu hv sel hk rfl scale.m_top model
  · exact windowRawAnchors prime place scale hα cost (show 0 < k by omega) hβ hc hD₀
      ef ep en nv cap p mp B U F w a _ j D rows

#print axioms CurveRawInput.chosen
end Q484.JointCrystal
