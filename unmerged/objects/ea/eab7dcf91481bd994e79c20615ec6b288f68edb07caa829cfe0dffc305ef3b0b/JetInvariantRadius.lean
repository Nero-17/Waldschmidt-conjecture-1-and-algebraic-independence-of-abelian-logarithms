import Q484.CrystalFull.JetElliptic
import Q484.CrystalFull.JetULift
namespace Q484.CrystalFull
open MvPowerSeries
variable {σ K : Type*} [Fintype σ] [NormedField K] [CharZero K] [IsUltrametricDist K]

def JetSeriesBound (ρ M : ℝ) (x : PowerSeries K) : Prop :=
  ∀ n : ℕ, ‖PowerSeries.coeff n x‖ * ρ^n ≤ M

set_option maxHeartbeats 1200000 in
theorem jetInvariant_radius {ρ A : ℝ} (hr : 0 < ρ) (ha : 1 ≤ A) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ 1 ∧
    ∀ (X Y b : MvPowerSeries (Option σ) K) (c : PowerSeries K) (v w : σ → PowerSeries K),
    JetSeriesBound ρ A (jetZeroRestriction X) →
    JetSeriesBound ρ A (jetZeroRestriction Y) →
    JetSeriesBound ρ A (jetZeroRestriction b) →
    JetSeriesBound ρ A c → (∀ j, JetSeriesBound ρ A (v j)) → (∀ j, JetSeriesBound ρ A (w j)) →
    (∀ j, pderiv (some j) X = Y*jetULift (v j)) →
    (∀ j, pderiv (some j) Y = (6*X^2-jetULift c)*jetULift (v j)) →
    (∀ j, pderiv (some j) b = X*jetULift (v j)+jetULift (w j)) →
    (mixedJetRadius ρ δ hr hδ).Bound X A ∧ (mixedJetRadius ρ δ hr hδ).Bound Y A ∧
    (mixedJetRadius ρ δ hr hδ).Bound b A := by
  obtain ⟨δ,hδ,le,hg⟩ := ellipticJetRadius (ι := Unit) (σ := σ) (K := K) hr ha
  refine ⟨δ,hδ,le,?_⟩
  intro X Y b c v w hx hy hb hc hv hw dx dy db
  let g : JetCoordinates Unit σ → MvPowerSeries (Option σ) K
    | .inl (_,i) => ![X,Y,b] i
    | .inr none => jetULift c
    | .inr (some (_,j,i)) => jetULift (![v j,w j] i)
  have bound := hg g (by
    rintro j (_ | ⟨a,k,i⟩) <;> exact jetULift_pderiv_some _ _)
    (fun j _ => dx j) (fun j _ => dy j) (fun j _ => db j) (by
      rintro (⟨a,i⟩ | (_ | ⟨a,j,i⟩)) n
      · rw [← jetZeroRestriction_coeff]
        fin_cases i
        · exact hx n
        · exact hy n
        · exact hb n
      · simpa only [g,jetULift_coeff] using hc n
      · fin_cases i
        · change ‖coeff (Finsupp.single none n) (jetULift (σ := σ) (v j))‖ * ρ^n ≤ A
          rw [jetULift_coeff]
          exact hv j n
        · change ‖coeff (Finsupp.single none n) (jetULift (σ := σ) (w j))‖ * ρ^n ≤ A
          rw [jetULift_coeff]
          exact hw j n)
  exact ⟨bound (.inl ((),0)),bound (.inl ((),1)),bound (.inl ((),2))⟩

end Q484.CrystalFull

