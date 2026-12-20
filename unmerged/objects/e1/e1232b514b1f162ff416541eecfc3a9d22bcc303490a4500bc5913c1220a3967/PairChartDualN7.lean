import Q484.JointCrystal.PairChartConjugateN7
import Q484.JointCrystal.PairOrbitCompatN7

namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Tensor Q484.Arch Q484.Smooth Q484.Mixed Q484.Quant Q484.CompareFull Q484.Local Q484.Readout
open scoped Classical
set_option maxHeartbeats 1800000

theorem pairChartDualN7 {k d m N J bad : ℕ} [NeZero N]
    {β G K L : Type} [Fintype β] [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra L K]
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[L] K) (π : Equiv.Perm G)
    (ζ : Kˣ) (κ : (ZMod N)ˣ) (hζ : g (ζ : K) = (ζ : K) ^ κ.val.val)
    (χ : G → G →* Kˣ) (label : G ≃ (Fin d → ZMod N))
    (hp : ∀ b y, χ b y = ζ ^ (dotProduct (label b) (label y)).val)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (phase r))
    (root : (ζ : K) ^ N = 1)
    (R : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hπ : ∀ y, label (π y) = (↑R : Matrix (Fin d) (Fin d) (ZMod N)).mulVec (label y))
    (hphase : ∀ r b, phase r b =
      (κ.val • (↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)).transpose).mulVec (label b))
    (V : Matrix (Fin d) (Fin d) ℂ)
    (Z : BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (tr : ∀ u, (Z u).map g = (Z u).submatrix (productPerm d J π) (productPerm d J π))
    (ε : ℝ)
    (split : ∀ r u, ∃ A E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (Z u).map τ.toRingHom = frequencyIdeal τ.toRingHom (fun _ : Fin k × β => χ)
        (fun _ => label) (fun _ => label.bijective) (fun _ => V) J r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∀ r u, ∃ A E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (Z u).map (orbitEmbedding τ g).toRingHom =
        frequencyIdeal (orbitEmbedding τ g).toRingHom (fun _ => χ)
          phase hq (fun _ => V) J r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  exact pairChartConjugateN7 τ g π ζ κ hζ χ label hp phase hq
    (Q484.JointCrystal.pairOrbitCompatN7 ζ κ root label π R phase hπ hphase) V Z tr ε split

#print axioms pairChartDualN7
end Q484.MovingCompare
