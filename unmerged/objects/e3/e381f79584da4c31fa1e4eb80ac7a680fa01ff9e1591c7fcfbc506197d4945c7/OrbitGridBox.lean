import Q484.ChartPhysical.DivisionGridBox
import Q484.HeightFull.OrbitGridUnit
namespace Q484.Height
open Q484.ChartPhysical Q484.Upper
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A

theorem orbitGridBox {κ : Type} [Fintype κ] [DecidableEq κ] (τ : F →+* ℂ)
    (idx : Fin d ≃ κ) (act : CoordinateAut κ N)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (e : G ≃ A)
    (flat : A → Fin d → Fin N)
    (hflat : ∀ x : G, flat (e x) = residuePoint x.toAdd)
    (raw : Matrix Y Y F) (a : A → (Fin d → ℕ) → F)
    (he : raw = shiftedJet (jetIndices d J) (globalJetOrder A d J) 1 a)
    (chart cut : Finset A) {keep : A → Prop}
    (hc : chart.card * R^40 ≤ Fintype.card A) (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
    (f : (Fin d → ℂ) → ℂ) (hjet : retainedJets Ω η L H bits J (symbolDirections M) f)
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (hk : ∀ x ∉ chart, keep x)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat x)) Ωᶜ)
    (hg : ∀ x, keep (e x) →
      let y := act (x.toAdd ∘ idx.symm)
      3 * η ≤ Metric.infDist (gridPoint (residuePoint (y ∘ idx))) Ωᶜ →
      ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        τ (a (e x) i) = holoMultiDeriv (symbolDirections M) i f
          (fun j => (gridPoint (residuePoint (y ∘ idx)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) :
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint ((orbitGridUnit idx act).val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * ((raw.submatrix p p).map τ - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  let lift : G ≃ (κ → ZMod N) :=
    { toFun := fun x => x.toAdd ∘ idx.symm
      invFun := fun y => Multiplicative.ofAdd (y ∘ idx)
      left_inv := by
        intro x
        change Multiplicative.ofAdd ((x.toAdd ∘ idx.symm) ∘ idx) = x
        rw [Function.comp_assoc, idx.symm_comp_self, Function.comp_id]
        rfl
      right_inv := by
        intro y
        change (y ∘ idx) ∘ idx.symm = y
        rw [Function.comp_assoc, idx.self_comp_symm, Function.comp_id] }
  let perm := e.symm.trans ((lift.trans act.toEquiv).trans (lift.symm.trans e))
  have hp (x : G) : flat (perm (e x)) = residuePoint (act (x.toAdd ∘ idx.symm) ∘ idx) := by
    simp only [perm,Equiv.trans_apply,Equiv.symm_apply_apply,hflat]
    rfl
  refine divisionGridBox τ (orbitGridUnit idx act) M V hVM hl hr hn hm e perm flat ?_
    raw a he chart cut hc ht f hjet hε hW hk htube ?_
  · intro x
    have h := orbitGridUnit_mulVec idx act (x.toAdd ∘ idx.symm)
    rw [Function.comp_assoc, idx.symm_comp_self, Function.comp_id] at h
    rw [hp,h]
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [hp]
    exact hg y

#print axioms orbitGridBox
end Q484.Height
