import Q484.MixedSlots.ThreeGridAllSitesN6
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Local Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 4000000
variable {d N J : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "I" => JetIndex d J × G
local notation "Y" => JetIndex d J × (Fin d → Fin N)

theorem threeShiftJointBoxN6 (M : Matrix (Fin d) (Fin d) ℂ)
    (S : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (π : Equiv.Perm I)
    (hπ : ∀ i, (π i).1 = i.1 ∧ (π i).2.toAdd = S.val.mulVec i.2.toAdd)
    (A C : Matrix I I ℂ) (hC : C = waveShear π A)
    (ℓ R a : ℕ) (ε b : ℝ)
    (source :
      let basis := signedColumns J (fun x : G => gridPoint (residuePoint x.toAdd))
        (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
      ∃ (inv : Matrix Y I ℂ) (err : Matrix I I ℂ) (B Z : Matrix Y Y ℂ),
      inv * basis = 1 ∧ inv * (A - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → B x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card I ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ b) :
      let basis := signedColumns J (fun x : G => gridPoint (residuePoint (S.val.mulVec x.toAdd)))
        (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
      ∃ (inv : Matrix Y I ℂ) (err : Matrix I I ℂ) (B Z : Matrix Y Y ℂ),
      inv * basis = 1 ∧ inv * (C - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → B x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card I ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ b := by
  have eq := threeGridCommonRawN6 J M 1 S π hπ
  simp only [one_mul, Units.val_one, Matrix.one_mulVec] at eq
  dsimp only
  rw [eq, hC]
  obtain ⟨inv,err,B,Z,hi,he,hbox,hr,herr,hB⟩ := source
  obtain ⟨hi',he',hn⟩ := threeGridReindexedBoxN6 π _ err inv _ B Z hi he
  exact ⟨inv.submatrix (Equiv.refl Y) π,waveShear π err,B,Z,hi',he',hbox,
    hr,hn.trans herr,hB⟩
#print axioms threeShiftJointBoxN6
end Q484.MixedSlots
