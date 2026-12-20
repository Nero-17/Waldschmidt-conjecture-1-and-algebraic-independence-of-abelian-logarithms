import Q484.MixedSlots.ThreeGridBox
import Q484.MixedFull.ProductGridBox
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

open MvPolynomial Q484.Local
theorem threeGridJet {Vars : Type} {K : Type} [Field K] [Algebra K F] [Normal K F] [Algebra K ℂ]
    (σ φ : F →ₐ[K] ℂ)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (e : G ≃ A) (s : Equiv.Perm A) :
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∃ γ : F ≃ₐ[K] F,
    (∀ z, σ (γ z) = φ z) ∧ g = U γ ∧
    let flat := fun y : A => residuePoint ((e.trans s).symm y).toAdd
    let perm := threeGridAction (e.trans s) g
    ∀ (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (x : Vars → F) (P : A → (Fin d → ℕ) → MvPolynomial Vars F)
    (chart cut : Finset A) {keep : A → Prop}
    (hc : chart.card * R^40 ≤ Fintype.card A) (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
    (f : (Fin d → ℂ) → ℂ) (hjet : retainedJets Ω η L H bits J (symbolDirections M) f)
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (hk : ∀ x ∉ chart, keep x)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat x)) Ωᶜ)
    (hg : ∀ y, keep y → 3 * η ≤ Metric.infDist (gridPoint (flat (perm y))) Ωᶜ →
      ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        φ.toRingHom (eval x (P y i)) = holoMultiDeriv (symbolDirections M) i f
          (fun j => (gridPoint (flat (perm y)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)),
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let raw := productJet J P
    let left := (waveShear ((p.trans (productPerm d J s)).trans p.symm) (raw.submatrix p p)).map (eval x)
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (left.map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  obtain ⟨g,γ,hγ,hu,box⟩ := threeGridBox (J := J) (L := L) (m := m) (R := R)
    (H := H) (bits := bits) σ φ U (e.trans s)
  refine ⟨g,γ,hγ,hu,?_⟩
  intro flat perm M V hVM hl hr hn hm x P chart cut keep hc ht Ω η ε W f hjet hε hW hk htube hg
  intro p raw left basis
  let t := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (e.trans s)
  have he : left = (raw.map (eval x)).submatrix t t := by
    apply Matrix.ext
    intro i j
    simp only [left, Matrix.map_apply, waveShear, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    rfl
  rw [he]
  exact box M V hVM hl hr hn hm _ (fun y k => eval x (P y k)) (evalProductJet x P)
    chart cut (keep := keep) hc ht f hjet hε hW hk htube hg
#print axioms threeGridJet
end Q484.ChartPhysical
