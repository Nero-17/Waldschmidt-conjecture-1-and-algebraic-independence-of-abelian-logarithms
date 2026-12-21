import Q484.MixedSlots.ThreeGridComplexTripleN7

namespace Q484.MixedSlots
open Q484.Crystal
open scoped PeriodPair
set_option backward.isDefEq.respectTransparency true

theorem threeShiftEtaCompactN7 (L : PeriodPair) (η : L.lattice.toAddSubgroup →+ ℂ)
    (K : Set ℂ) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ), 0 < N → ∀ z ∈ K,
      ∀ v : L.lattice.toAddSubgroup, v.val = N • z → ‖η v / N‖ ≤ B := by
  classical
  have hb (i : Fin 2) : L.basis i ∈ L.lattice := by
    rw [L.lattice_eq_span_range_basis]
    exact Submodule.subset_span ⟨i,rfl⟩
  let T : ℂ →ₗ[ℝ] ℂ := L.basis.constr ℝ (fun i => η ⟨L.basis i,hb i⟩)
  have agree (x : ℂ) (hx : x ∈ Submodule.span ℤ (Set.range L.basis)) :
      ∀ v : L.lattice.toAddSubgroup, v.val = x → η v = T x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      intro v hv
      rw [show v = ⟨L.basis i,hb i⟩ from Subtype.ext hv]
      simp [T]
    | zero =>
      intro v hv
      rw [show v = 0 from Subtype.ext hv,map_zero,map_zero]
    | add x y hx hy ix iy =>
      have mx : x ∈ L.lattice := by rwa [L.lattice_eq_span_range_basis]
      have my : y ∈ L.lattice := by rwa [L.lattice_eq_span_range_basis]
      intro v hv
      rw [show v = (⟨x,mx⟩ : L.lattice.toAddSubgroup) + ⟨y,my⟩ from Subtype.ext hv,
        map_add,map_add,ix _ rfl,iy _ rfl]
    | smul a x hx ix =>
      have mx : x ∈ L.lattice := by rwa [L.lattice_eq_span_range_basis]
      intro v hv
      rw [show v = a • (⟨x,mx⟩ : L.lattice.toAddSubgroup) from Subtype.ext hv,
        map_zsmul,map_zsmul,ix _ rfl]
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn T.continuous_of_finiteDimensional.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro N hn z hz v hv
  have hm : v.val ∈ Submodule.span ℤ (Set.range L.basis) := by
    rw [← L.lattice_eq_span_range_basis]
    exact v.property
  rw [agree _ hm v rfl,hv,map_nsmul,nsmul_eq_mul,mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne' : (N : ℂ) ≠ 0)]
  exact (hB z hz).trans (le_max_left _ _)

theorem threeShiftEtaTripleN7 {E : Type} [AddCommGroup E] (L : PeriodPair)
    (q : ℂ →+ E) (ker : ∀ z, q z = 0 ↔ z ∈ L.lattice)
    (η : L.lattice.toAddSubgroup →+ ℂ) (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ a y : E, (¬ ∃ u : ℂ, q u = y-a ∧ ‖u‖ ≤ δ/(3*N)) →
      ∀ z ∈ K, q z = y-a → ∀ v : L.lattice.toAddSubgroup, v.val = N • z → ∀ j : Fin 3,
      ‖(![η v/N-tracePeriodZeta L z, ℘[L] z, ℘'[L] z] : Fin 3 → ℂ) j‖ ≤
        C / (δ/(3*N))^3 := by
  obtain ⟨B,hb,h⟩ := threeShiftEtaCompactN7 L η K hK
  obtain ⟨C,hc,t⟩ := threeGridComplexTripleN7 L q ker K hK B hb
  exact ⟨C,hc,fun N hn δ hd h1 a y miss z hz he v hv =>
    t N hn δ hd h1 a y miss z hz he _ (h N hn z hz v hv)⟩

#print axioms threeShiftEtaCompactN7
#print axioms threeShiftEtaTripleN7
end Q484.MixedSlots
