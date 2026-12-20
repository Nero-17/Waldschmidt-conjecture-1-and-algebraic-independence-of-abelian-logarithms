import Q484.JointCrystal.PairChartPhysicalN7
import Q484.JointCrystal.PairOrbitTransportN6

namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Tensor Q484.Arch Q484.Smooth Q484.Mixed Q484.Quant Q484.CompareFull Q484.Local Q484.Readout
open scoped Classical
set_option maxHeartbeats 1800000

theorem pairChartSupportN7 {k d m N J bad : ℕ} [NeZero N]
    {β G K L : Type} [Fintype β] [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra L K]
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[L] K) (π : Equiv.Perm G)
    (ζ : Kˣ) (κ : (ZMod N)ˣ) (hζ : g (ζ : K) = (ζ : K) ^ κ.val.val)
    (χ : G → G →* Kˣ) (label : G ≃ (Fin d → ZMod N))
    (hp : ∀ b y, χ b y = ζ ^ (dotProduct (label b) (label y)).val)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (phase r))
    (compat : ∀ r b y, (ζ : K) ^ (dotProduct (phase r b) (label (π y))).val =
      ((ζ : K) ^ κ.val.val) ^ (dotProduct (label b) (label y)).val)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (Z : BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (tr : ∀ u, (Z u).map g = (Z u).submatrix (productPerm d J π) (productPerm d J π))
    (ε : ℝ) (skipped : Finset G)
    (split : ∀ r u, ∃ A E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (Z u).map τ.toRingHom = frequencyIdeal τ.toRingHom (fun _ : Fin k × β => χ)
        (fun _ => label) (fun _ => label.bijective) (fun _ => V) J r u + A + E ∧
      A.rank ≤ bad ∧ (∀ i : JetIndex d J × G, i.2 ∉ skipped → ∀ j, A i j = 0) ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∀ r u, ∃ A E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (Z u).map (orbitEmbedding τ g).toRingHom =
        frequencyIdeal (orbitEmbedding τ g).toRingHom (fun _ => χ)
          phase hq (fun _ => V) J r u + A + E ∧
      A.rank ≤ bad ∧ (∀ i : JetIndex d J × G, i.2 ∉ skipped.map π.symm.toEmbedding → ∀ j, A i j = 0) ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro r u
  obtain ⟨A,E,hs,hr,hrow,he⟩ := split r u
  let p := productPerm d J π
  have hsupp (i : JetIndex d J × G) (hi : i.2 ∉ skipped.map π.symm.toEmbedding)
      (j : JetIndex d J × G) : A.submatrix p p i j = 0 := by
    apply hrow (p i) _ (p j)
    intro hy
    apply hi
    exact Finset.mem_map.mpr ⟨π i.2, hy, π.symm_apply_apply i.2⟩
  refine ⟨A.submatrix p p, E.submatrix p p, ?_, (Matrix.rank_submatrix_le _ _ _).trans hr,
    hsupp, fun i j => he (p i) (p j)⟩
  have hm : (Z u).map (orbitEmbedding τ g).toRingHom = ((Z u).map τ.toRingHom).submatrix p p :=
    congrArg (fun M => Matrix.map M τ.toRingHom) (tr u)
  have charEq (v : Fin d → ZMod N) (y : G) :
      τ.toRingHom (globalShiftChar χ label label.bijective v (π y) : K) =
        (orbitEmbedding τ g).toRingHom (globalShiftChar χ (phase r) (hq r) v y : K) := by
    let b := (Equiv.ofBijective (phase r) (hq r)).symm v
    have hb : phase r b = v := (Equiv.ofBijective (phase r) (hq r)).apply_symm_apply v
    have hl : label ((Equiv.ofBijective label label.bijective).symm v) = v :=
      (Equiv.ofBijective label label.bijective).apply_symm_apply v
    change τ (χ ((Equiv.ofBijective label label.bijective).symm v) (π y) : K) = τ (g (χ b y : K))
    rw [hp, hp, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow g, hζ, hl]
    exact congrArg τ (by simpa only [hb] using compat r b y)
  rw [hm, hs]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, frequencyIdeal, globalShiftLetter,
    shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk, Equiv.refl_apply,
    p, productPerm, Equiv.prodCongr_apply, Prod.map, Equiv.apply_eq_iff_eq,
    stationJetCoeff]
  have hc := charEq (fun t => -(u.val t : ZMod N)) j.2
  rw [hc]
  <;> congr 3

#print axioms pairChartSupportN7
end Q484.MovingCompare


