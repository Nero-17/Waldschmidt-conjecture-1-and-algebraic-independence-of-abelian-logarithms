import Q484.JointCrystal.PairChartDualN7
import Q484.JointCrystal.PairOrbitCompatN7
import Q484.Smooth.GlobalJetRelabel

namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Tensor Q484.Arch Q484.Smooth Q484.Mixed Q484.Quant Q484.CompareFull Q484.Local Q484.Readout
open scoped Classical
set_option maxHeartbeats 1800000

open Q484.Compression Matrix
theorem pairChartRelabelN7 {k d m N J bad : ℕ} [NeZero N]
    {β G K L : Type} [Fintype β] [DecidableEq β] [Group G] [Fintype G] [DecidableEq G]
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
    (hstd : τ (ζ : K) = ZMod.stdAddChar (1 : ZMod N))
    (V : Matrix (Fin d) (Fin d) ℂ)
    (Z : BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (tr : ∀ u, (Z u).map g = (Z u).submatrix (productPerm d J π) (productPerm d J π))
    (ε : ℝ)
    (split : ∀ r u, ∃ A E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (Z u).map τ.toRingHom = frequencyIdeal τ.toRingHom (fun _ : Fin k × β => χ)
        (fun _ => label) (fun _ => label.bijective) (fun _ => V) J r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    (∀ r u, ∃ A E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (Z u).map (orbitEmbedding τ g).toRingHom =
        frequencyIdeal (orbitEmbedding τ g).toRingHom (fun _ => χ)
          phase hq (fun _ => V) J r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (full : Finset σ) (L₀ : ℕ)
      (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → K)
      (l : ↥(allSelections (Fin k) (β × Fin d)) → ZMod N) (s : ℤ),
      globalJet full m L₀ J v (fun _ => χ) ((ζ : K) ^ s) (fun _ => label) l =
      globalJet full m L₀ J v (fun _ => χ) ((g.symm (ζ : K)) ^ s) phase
        (globalRelabel κ R.val l) := by
  constructor
  · exact pairChartDualN7 τ g π ζ κ hζ χ label hp phase hq root R hπ hphase V Z tr ε split
  intro σ _ _ full L₀ v l s
  refine globalJet_relabel full m L₀ J v (fun _ => χ) κ R.val (fun _ => label)
    phase l ?_ (orbitEmbedding τ g).toRingHom (ζ : K) (g.symm (ζ : K)) ?_ ?_ s
  · intro r a j
    have he := Q484.JointCrystal.pairOrbitDualN7 R κ.val.val (label a)
      (Pi.single j 1)
    rw [hphase]
    rw [Matrix.mulVec_single_one] at he
    simpa [dotProduct, Pi.single_apply, ZMod.natCast_zmod_val] using he
  · change τ (g (ζ : K)) = _
    rw [hζ, map_pow, hstd]
    have aux (n : ℕ) : ZMod.stdAddChar (1 : ZMod N) ^ n = ZMod.stdAddChar (n : ZMod N) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, Nat.cast_succ, AddChar.map_add_eq_mul]
    rw [aux, ZMod.natCast_zmod_val]
  · change τ (g (g.symm (ζ : K))) = _
    rw [AlgEquiv.apply_symm_apply, hstd]

#print axioms pairChartRelabelN7
end Q484.MovingCompare
