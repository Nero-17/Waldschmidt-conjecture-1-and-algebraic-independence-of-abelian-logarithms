import Q484.QuantFull.MixedActualBox
import Q484.MixedFull.ProductJet
namespace Q484.QuantTheta
open Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Q484.Main Q484.Readout Q484.Stopping
open scoped Fin.CommRing
variable {d N J m L H bits R : ℕ} [NeZero N] {U : Type} [Fintype U] [DecidableEq U] {F : Type} [Field F]
    {Γ E : Type} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    (e : Fin d ≃ Letter U)
    (label : (U → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ gal₀ : Γ, gal₀ • (N • Q) = N • Q)
local notation "A" => FullGrid U N
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A


def RawOrbit (J m L R : ℕ) (gal₀ : Γ) (τ : F →+* ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) (a : A → (Fin d → ℕ) → F) (ε W : ℝ) : Prop :=
  ∃ (chart cut : Finset A) (keep : A → Prop) (Ω : Set (Fin d → ℝ)) (η : ℝ)
      (H bits : ℕ) (f : (Fin d → ℂ) → ℂ),
    chart.card * R^40 ≤ Fintype.card A ∧ cut.card * R^40 ≤ Fintype.card A ∧
    retainedJets Ω η L H bits J (symbolDirections M) f ∧
    (Fintype.card (JetIndex d J × Multiplicative A):ℝ)*(1/2:ℝ)^bits ≤ ε ∧
    (2*(m:ℝ)^2+1)^d * 2^H ≤ W ∧
    (∀ x ∉ chart, keep x) ∧
    (∀ x ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (mixedFlat e N x)) Ωᶜ) ∧
    ∀ x, keep x → 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (mixedFlat e N (fullGridPerm label hi ho Q hf gal₀ x))) Ωᶜ →
      ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        τ (a x i) = holoMultiDeriv (symbolDirections M) i f
          (fun j => (Q484.FourierCut.gridPoint (mixedFlat e N (fullGridPerm label hi ho Q hf gal₀ x)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)

theorem rawOrbitBox (gal₀ : Γ) (τ : F →+* ℂ)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (a : A → (Fin d → ℕ) → F) (ε W : ℝ)
    (rows : RawOrbit e label hi ho Q hf J m L R gal₀ τ M a ε W) :
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (mixedOrder e N)
    let g := reindexUnit e (globalLetter label hi ho Q hf gal₀)
    let basis := signedColumns J (fun x : G => Q484.FourierCut.gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (((productJet J a).submatrix p p).map τ - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  obtain ⟨chart,cut,keep,Ω,η,H,bits,f,hc,ht,hjet,hε,hW,hk,htube,hg⟩ := rows
  exact mixedActualBox e label hi ho Q hf gal₀ τ M V hVM hl hr hn hm
    (productJet J a) a rfl chart cut hc ht f hjet hε hW hk htube hg

#print axioms rawOrbitBox
end Q484.QuantTheta
