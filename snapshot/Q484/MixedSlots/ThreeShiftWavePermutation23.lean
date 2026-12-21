import Q484.MixedSlots.ThreeShiftLedgerPermutation23
import Q484.MixedSlots.ThreeGridJet

namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut Q484.Local
open MvPolynomial
open scoped Classical
variable {d N J : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G

theorem threeShiftWavePermutation23 {A F Vars : Type} [Field F] [Fintype A] [DecidableEq A]
    (e : G ≃ A) (S : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) :
    ∃ π : Equiv.Perm X,
      (∀ i, (π i).1 = i.1 ∧ (π i).2.toAdd = S.val.mulVec i.2.toAdd) ∧
      (∀ i, e (π i).2 = threeGridAction e S (e i.2)) ∧
      ∀ (x : Vars → F) (P : A → (Fin d → ℕ) → MvPolynomial Vars F) (φ : F →+* ℂ),
        let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
        let raw := productJet J P
        let s := threeGridAction e S
        let left := (waveShear ((p.trans (productPerm d J s)).trans p.symm)
          (raw.submatrix p p)).map (eval x)
        left.map φ = waveShear π (((raw.submatrix p p).map (eval x)).map φ) := by
  obtain ⟨π, hπ, hpoint⟩ := threeShiftLedgerPermutation23 (J := J) e S
  refine ⟨π, hπ, hpoint, ?_⟩
  intro x P φ p raw s left
  have hp (i : X) : productPerm d J s (p i) = p (π i) := by
    apply Prod.ext
    · exact (hπ i).1.symm
    · exact (hpoint i).symm
  apply Matrix.ext
  intro i j
  simp only [left, Matrix.map_apply, waveShear, Matrix.submatrix_apply,
    Equiv.trans_apply, Equiv.apply_symm_apply, hp]

#print axioms threeShiftWavePermutation23
end Q484.MixedSlots
