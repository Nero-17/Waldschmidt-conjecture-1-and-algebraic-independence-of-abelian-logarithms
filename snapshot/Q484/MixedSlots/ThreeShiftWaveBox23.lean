import Q484.MixedSlots.ThreeShiftWavePermutation23
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Local Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 4000000
variable {d N J : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "I" => JetIndex d J × G
local notation "Y" => JetIndex d J × (Fin d → Fin N)

theorem threeShiftWaveBox23 {T F Vars : Type} [Field F] [Fintype T] [DecidableEq T]
    (e : G ≃ T) (x : Vars → F) (P : T → (Fin d → ℕ) → MvPolynomial Vars F)
    (φ : F →+* ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (S : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (ℓ R a : ℕ) (ε b : ℝ) :
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let raw := productJet J P
    let s := threeGridAction e S
    let A := ((raw.submatrix p p).map (eval x)).map φ
    let C := ((waveShear ((p.trans (productPerm d J s)).trans p.symm)
      (raw.submatrix p p)).map (eval x)).map φ
    (
      let basis := signedColumns J (fun x : G => gridPoint (residuePoint x.toAdd))
        (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
      ∃ (inv : Matrix Y I ℂ) (err : Matrix I I ℂ) (B Z : Matrix Y Y ℂ),
      inv * basis = 1 ∧ inv * (A - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → B x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card I ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ b) →
      let basis := signedColumns J (fun x : G => gridPoint (residuePoint (S.val.mulVec x.toAdd)))
        (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
      ∃ (inv : Matrix Y I ℂ) (err : Matrix I I ℂ) (B Z : Matrix Y Y ℂ),
      inv * basis = 1 ∧ inv * (C - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → B x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card I ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ b := by
  intro p raw s A C source
  obtain ⟨π, hπ, _, he⟩ := threeShiftWavePermutation23 (J := J) (F := F) (Vars := Vars) e S
  have hC : C = waveShear π A := he x P φ
  exact threeShiftJointBoxN6 M S π hπ A C hC ℓ R a ε b source

#print axioms threeShiftWaveBox23
end Q484.MixedSlots
