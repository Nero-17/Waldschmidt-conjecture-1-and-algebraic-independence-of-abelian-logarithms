import Q484.SingleCrystal.OrbitWindow
import Q484.SingleCrystal.StationRows
namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

def CurveStationWindow (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I J → ℂ) : Prop :=
  ∀ (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (a : MarkIndex I J ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
    let k := 2 * degreeBound p
    let d := Fintype.card (FrameWord I J k)
    let w := tensorPower k x
    let e : FrameWord I J k := fun _ => .scalar
    let G := symmetryForms (Col I J) k
    ∃ (k₀ l b : ℕ), 0 < k₀ ∧ l.Prime ∧ 0 < b ∧
      ∀ (j q : ℕ → ℕ) (S : ℕ → Finset ℕ),
        Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop →
        Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, DenseSelectedAt e w G k₀ l b d r (j r) (q r) (S r)) →
        (∀ᶠ r in atTop, S r = Q484.Main.primeWindowSet (window b r (j r))) →
        Tendsto (fun r => window b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, ∀ l ∈ S r, window b r (j r) ≤ l) →
        let N := fun r => (Q484.Main.sampledIndex
          (stageSystem w G d (level b d) (cutoff b) r (j r)) (S r) (q r))^k₀
        ∀ [∀ r, ∀ t : ↥(S r), Fact t.val.Prime] [∀ r, NeZero (N r)],
        (∀ r, ∀ t : ↥(S r), t.val ∣ N r) →
        Nonempty (Q484.SingleCrystal.CurveOrbitModels e₀ e w G k₀ b d j q S) ∧
        ∃ D : ℕ, 0 < D ∧ ∀ᶠ r in atTop,
          let F := stageSystem w G d (level b d) (cutoff b) r (j r)
          let m := Q484.Main.sampledIndex F (S r) (q r)
          ∀ y : Node I J (m^D), (∀ i, (y i).val = a i) →
          ∃ (c : Node I J (m^D) → Cross I J ℂ) (c₀ z : Cross I J K),
            Q484.SingleCrystal.StationAt (equationSpace ℂ F) (frameForm (coeff p))
              (physicalJet k U c (gridValue p) y) m
              (receivingJet p mp B c₀ z y =
                Q484.Readout.pureCoordinates k (jetDirection I J K))

theorem CurveStationWindow.orbit {e₀ : ℤ} {mp : MarkIndex I J → K}
    {B : Matrix (Fin 2) (Fin 2) K} {U : Matrix (Fin 2) (Fin 2) ℂ} {x : Col I J → ℂ}
    (data : CurveStationWindow e₀ mp B U x) : CurveOrbitWindow e₀ mp B U x := by
  intro p a ha k d w e G
  obtain ⟨k₀,l,b,hk,hl,hb,build⟩ := data p a ha
  refine ⟨k₀,l,b,hk,hl,hb,?_⟩
  intro j q S ht hd sel he hw lower N _ _ dvd
  obtain ⟨C,D,hD,arith⟩ := build j q S ht hd sel he hw lower dvd
  refine ⟨C,D,hD,?_⟩
  have htop := (selected_anchor a hD hb ht (k₀ := k₀) (l := l)
    (e := e) (w := w) (G := G) (j := j) (q := q) (S := S) (by exact sel)).1
  filter_upwards [arith, htop.eventually (eventually_gt_atTop 0)] with r hr hm
  intro F m y hy
  obtain ⟨c,c₀,z,station⟩ := hr y hy
  exact ⟨c,c₀,z,station.arithmetic hm⟩

#print axioms CurveStationWindow.orbit
end Q484.JointCrystal
