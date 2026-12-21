import Q484.ChartPhysical.DivisionGridBox
import Q484.Spread.GaloisCoverField
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A

def threeGridAction (e : G ≃ A) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) :
    Equiv.Perm A where
  toFun y := e (Multiplicative.ofAdd (g.val.mulVec (e.symm y).toAdd))
  invFun y := e (Multiplicative.ofAdd (g.inv.mulVec (e.symm y).toAdd))
  left_inv y := by
    simp only [Equiv.symm_apply_apply, show ∀ z : Fin d → ZMod N, (Multiplicative.ofAdd z).toAdd = z from fun _ => rfl, Matrix.mulVec_mulVec,
      g.inv_val, Matrix.one_mulVec, show ∀ z : G, Multiplicative.ofAdd z.toAdd = z from fun _ => rfl, Equiv.apply_symm_apply]
  right_inv y := by
    simp only [Equiv.symm_apply_apply, show ∀ z : Fin d → ZMod N, (Multiplicative.ofAdd z).toAdd = z from fun _ => rfl, Matrix.mulVec_mulVec,
      g.val_inv, Matrix.one_mulVec, show ∀ z : G, Multiplicative.ofAdd z.toAdd = z from fun _ => rfl, Equiv.apply_symm_apply]

theorem threeGridBox {K : Type} [Field K] [Algebra K F] [Normal K F] [Algebra K ℂ]
    (σ φ : F →ₐ[K] ℂ)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (e : G ≃ A) :
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∃ γ : F ≃ₐ[K] F,
    (∀ z, σ (γ z) = φ z) ∧ g = U γ ∧
    let flat := fun y : A => residuePoint (e.symm y).toAdd
    let perm := threeGridAction e g
    ∀ (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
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
    (hg : ∀ x, keep x → 3 * η ≤ Metric.infDist (gridPoint (flat (perm x))) Ωᶜ →
      ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        φ.toRingHom (a x i) = holoMultiDeriv (symbolDirections M) i f
          (fun j => (gridPoint (flat (perm x)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)),
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * ((raw.submatrix p p).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  obtain ⟨γ, hγ⟩ := Q484.Spread.conjugateRingMaps (F := K) σ.toRingHom φ.toRingHom
    (fun x => (σ.commutes x).trans (φ.commutes x).symm)
  refine ⟨U γ, γ, hγ, rfl, ?_⟩
  intro flat perm M V hVM hl hr hn hm raw a he chart cut keep hc ht Ω η ε W f hjet hε hW hk htube hg
  refine divisionGridBox φ.toRingHom (U γ) M V hVM hl hr hn hm e perm flat ?_ raw a he
    chart cut (keep := keep) hc ht f hjet hε hW hk htube hg
  intro x
  simp [flat, perm, threeGridAction]
#print axioms threeGridBox
end Q484.ChartPhysical
