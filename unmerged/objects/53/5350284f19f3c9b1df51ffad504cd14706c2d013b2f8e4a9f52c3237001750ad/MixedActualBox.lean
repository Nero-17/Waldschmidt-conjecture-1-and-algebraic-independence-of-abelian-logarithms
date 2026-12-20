import Q484.QuantFull.MixedLeftIdeal
import Q484.ChartPhysical.DivisionGridBox
import Q484.ChartPhysical.DivisionPerm
import Q484.ChartPhysical.DivisionLeft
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

noncomputable def mixedFlat (e : Fin d ≃ Letter U) (N : ℕ) [NeZero N] (x : FullGrid U N) :=
  fullGridEquiv U N x ∘ e

theorem mixedPerm (gal₀ : Γ) (x : G) :
    let g := reindexUnit e (globalLetter label hi ho Q hf gal₀)
    mixedFlat e N (fullGridPerm label hi ho Q hf gal₀ (mixedOrder e N x)) =
      residuePoint (g.val.mulVec x.toAdd) := by
  intro g
  let y := mixedOrder e N x
  have eq (z : FullGrid U N) :
      gridEncoding e N z = globalRow z.1.val z.2.1 z.2.2 ∘ e := by
    funext i
    exact congrFun (fullGridEquiv_cast U N z) (e i)
  have hx : x.toAdd = globalRow y.1.val y.2.1 y.2.2 ∘ e :=
    ((gridEncoding e N).apply_symm_apply x.toAdd).symm.trans (eq y)
  have hrow : g.val.mulVec x.toAdd = gridEncoding e N (fullGridPerm label hi ho Q hf gal₀ y) := by
    unfold g
    rw [hx, reindexUnit_mulVec, globalLetter_fullGridPerm, eq]
  rw [hrow]
  exact ((mixedResidue d N).apply_symm_apply (mixedFlat e N (fullGridPerm label hi ho Q hf gal₀ y))).symm

theorem mixedActualBox (gal₀ : Γ) (τ : F →+* ℂ)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (raw : Matrix Y Y F) (a : A → (Fin d → ℕ) → F)
    (he : raw = shiftedJet (jetIndices d J) (globalJetOrder A d J) 1 a)
    (chart cut : Finset A) {keep : A → Prop}
    (hc : chart.card * R^40 ≤ Fintype.card A) (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
    (f : (Fin d → ℂ) → ℂ) (hjet : retainedJets Ω η L H bits J (symbolDirections M) f)
    (hε : (Fintype.card (JetIndex d J × Multiplicative A):ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (hk : ∀ x ∉ chart, keep x)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (mixedFlat e N x)) Ωᶜ)
    (hg : ∀ x, keep x → 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (mixedFlat e N (fullGridPerm label hi ho Q hf gal₀ x))) Ωᶜ →
      ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        τ (a x i) = holoMultiDeriv (symbolDirections M) i f
          (fun j => (Q484.FourierCut.gridPoint (mixedFlat e N (fullGridPerm label hi ho Q hf gal₀ x)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) :
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (mixedOrder e N)
    let g := reindexUnit e (globalLetter label hi ho Q hf gal₀)
    let basis := signedColumns J (fun x : G => Q484.FourierCut.gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * ((raw.submatrix p p).map τ - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  intro p g basis
  have hcX : Fintype.card X = Fintype.card (JetIndex d J × Multiplicative A) :=
    Fintype.card_congr (Equiv.prodCongr (Equiv.refl _) ((mixedOrder e N).trans Multiplicative.ofAdd))
  exact divisionGridBox τ g M V hVM hl hr hn hm (mixedOrder e N)
    (fullGridPerm label hi ho Q hf gal₀) (mixedFlat e N) (mixedPerm e label hi ho Q hf gal₀)
    raw a he chart cut hc ht f hjet (by rw [hcX]; exact hε) hW hk htube hg

#print axioms mixedActualBox
end Q484.QuantTheta


