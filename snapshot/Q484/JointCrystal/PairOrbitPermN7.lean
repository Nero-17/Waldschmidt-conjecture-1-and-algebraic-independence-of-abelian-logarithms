import Q484.JointCrystal.PairChartCanonicalN7

namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Tensor Q484.Arch Q484.Smooth Q484.Mixed Q484.Quant Q484.CompareFull Q484.Local Q484.Readout
open scoped Classical
set_option maxHeartbeats 1800000

noncomputable def pairOrbitPermN7 {d N : ℕ} {G : Type}
    (label : G ≃ (Fin d → ZMod N)) (R : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) :
    Equiv.Perm G where
  toFun y := label.symm ((↑R : Matrix (Fin d) (Fin d) (ZMod N)).mulVec (label y))
  invFun y := label.symm ((↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)).mulVec (label y))
  left_inv y := by
    simp only [label.apply_symm_apply, Matrix.mulVec_mulVec, Units.inv_mul,
      Matrix.one_mulVec, label.symm_apply_apply]
  right_inv y := by
    simp only [label.apply_symm_apply, Matrix.mulVec_mulVec, Units.mul_inv,
      Matrix.one_mulVec, label.symm_apply_apply]

theorem pairOrbitPermLabelN7 {d N : ℕ} {G : Type}
    (label : G ≃ (Fin d → ZMod N)) (R : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (y : G) : label (pairOrbitPermN7 label R y) =
      (↑R : Matrix (Fin d) (Fin d) (ZMod N)).mulVec (label y) :=
  label.apply_symm_apply _

theorem pairChartPermN7 {k d m N J bad : ℕ} [NeZero N]
    {β G K L : Type} [Fintype β] [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra L K]
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[L] K)
    (ζ : Kˣ) (κ : (ZMod N)ˣ) (hζ : g (ζ : K) = (ζ : K) ^ κ.val.val)
    (χ : G → G →* Kˣ) (label : G ≃ (Fin d → ZMod N))
    (hp : ∀ b y, χ b y = ζ ^ (dotProduct (label b) (label y)).val)
    (root : (ζ : K) ^ N = 1)
    (R : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (Z : BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (tr : ∀ u, (Z u).map g = (Z u).submatrix
      (productPerm d J (pairOrbitPermN7 label R)) (productPerm d J (pairOrbitPermN7 label R)))
    (ε : ℝ)
    (split : ∀ r u, ∃ A E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (Z u).map τ.toRingHom = frequencyIdeal τ.toRingHom (fun _ : Fin k × β => χ)
        (fun _ => label) (fun _ => label.bijective) (fun _ => V) J r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    let phase := fun (_ : Fin k × β) (b : G) =>
      (κ.val • (↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)).transpose).mulVec (label b)
    let hq := Q484.JointCrystal.pairOrbitBijectiveN7 κ label R phase (fun _ _ => rfl)
    ∀ r u, ∃ A E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (Z u).map (orbitEmbedding τ g).toRingHom =
        frequencyIdeal (orbitEmbedding τ g).toRingHom (fun _ => χ)
          phase hq (fun _ => V) J r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε :=
  pairChartCanonicalN7 τ g (pairOrbitPermN7 label R) ζ κ hζ χ label hp root R
    (pairOrbitPermLabelN7 label R) V Z tr ε split

#print axioms pairChartPermN7
end Q484.MovingCompare
