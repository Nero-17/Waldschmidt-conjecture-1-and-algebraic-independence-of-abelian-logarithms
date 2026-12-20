import Q484.Height.ResidualGrid

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Criterion Q484.Main MvPolynomial Filter
noncomputable section
variable {I J K : Type} [Field K] [CharZero K] [Finite I] [Finite J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem rankStopReadResidual
    (fst snd : J → I) (ε : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (x : MarkIndex I J → K) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ) (_hp : p ≠ 0) (_hz : aeval x p = 0)
    (a : MarkIndex I J → ℤ) (ha : aeval (fun i => (a i : ℂ)) p ≠ 0)
    (r : ℕ) (c : (Fin (2*r) → Col I J) → ℚ)
    (hc : ∀ y, continuousRationalFunctional ℂ c (markedSample r U y) =
      U.det ^ r * aeval y p)
    (v : I → ℂ × ℂ) (z : J → ℂ)
    (available : ∃ b : ℕ, ∀ L : ℕ, ∃ l ≥ L,
      Nonempty (MarkedResidual fst snd ε 1 U v z p (aeval x p) a r
        (continuousRationalFunctional ℂ c) b l)) :
    Nonempty (MarkedGrid U p (aeval x p) a r (continuousRationalFunctional ℂ c)) := by
  obtain ⟨A₀,hA⟩ := (Set.finite_range (fun i : Fin 2 × Fin 2 => ‖U i.1 i.2‖)).bddAbove
  have hu (a b) : ‖U a b‖ ≤ A₀ := hA ⟨(a,b), rfl⟩
  have hA₀ : 0 ≤ A₀ := (norm_nonneg _).trans (hu 0 0)
  obtain ⟨V,hV⟩ := (Set.finite_range (fun i => ‖v i‖)).bddAbove
  obtain ⟨Z,hz'⟩ := (Set.finite_range (fun j => ‖z j‖)).bddAbove
  have hv (i) : ‖v i‖ ≤ V := hV ⟨i,rfl⟩
  have hZ (j) : ‖z j‖ ≤ Z := hz' ⟨j,rfl⟩
  let y := fun i => (a i : ℂ)
  let Φ := continuousRationalFunctional ℂ c
  have hne : Φ (markedSample r U y) ≠ 0 := by
    rw [show Φ (markedSample r U y) = _ from hc y]
    exact mul_ne_zero (pow_ne_zero _ hU) ha
  obtain ⟨b,levels⟩ := available
  obtain ⟨d,hd⟩ := polyGrowth p (aeval y p) b
  obtain ⟨s,hs⟩ := marked_scale_bounds 1 ε A₀ V Z ‖U.det‖ b r (Fintype.card (Col I J))
  obtain ⟨L,hL⟩ := eventually_atTop.1
    ((eventually_anchor_bounds Φ (markedSample r U y) hne).and (hd.and hs))
  let B := b + d + s + 1
  obtain ⟨l,hl,⟨D⟩⟩ := levels (32 + L + B)
  have hlk := D.lower
  have hk : 1 ≤ (D.k : ℝ) := by exact_mod_cast (show 1 ≤ D.k by omega)
  obtain ⟨anc,rat,C,hC,he,hin,cu,cc,scale⟩ := hL D.k (by omega)
  obtain ⟨hφ,hy,hm⟩ := anc B (by unfold B; omega)
  have eq : D.m none = y := D.anchor
  rw [← eq] at hy hm rat
  refine grid_at_scale r fst snd ε 1 U v z one_ne_zero hU p (aeval x p) a Φ
    D.N D.m D.anchor D.d D.W D.stable D.T D.E D.A D.R D.ε l D.k B
    (by omega) hlk D.upper (by omega) D.kernel D.pivot D.embedded D.det D.pos
    D.adj D.residual (by simpa using D.small) hφ hy hm ?_ ?_
    A₀ V Z ((D.k:ℝ)^b) C hA₀ hu D.node hv hZ hC he hin cu cc ?_ D.trace
  · exact fun i => (D.weight i).trans (pow_le_pow_right₀ hk (by unfold B; omega))
  · exact fun i => (rat (D.m i) (D.node i)).trans (pow_le_pow_right₀ hk (by unfold B; omega))
  · exact scale.trans (pow_le_pow_right₀ hk (by unfold B; omega))

end
end Q484.Height

#print axioms Q484.Height.rankStopReadResidual

