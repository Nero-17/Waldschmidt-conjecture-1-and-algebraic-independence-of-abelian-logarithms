import JActualHeightMarkedMultiple
namespace Q484.Height

theorem actualMarkedTorusExponent {G H : Type*} [CommGroup G] [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    {J : Type*} [Finite J] {C : J → Type*} [∀ j, CommGroup (C j)] [∀ j, Finite (C j)]
    (bad : ∀ j, G →* C j) (loc : G →* H)
    (U : Subgroup H) (ho : IsOpen (U : Set H)) :
    ∃ n : ℕ, 0 < n ∧ ∀ P : G, (∀ j, bad j (P ^ n) = 1) ∧ loc (P ^ n) ∈ U := by
  classical
  let V := fun y : H => {x : H | x / y ∈ U}
  have op (y : H) : IsOpen (V y) := by
    have hc : Continuous (fun x : H => x / y) := by
      simp only [div_eq_mul_inv]
      exact continuous_id.mul continuous_const
    exact ho.preimage hc
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover V op (by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,show x / x ∈ U by simp⟩)
  let proj := QuotientGroup.mk' U
  have surj : Function.Surjective (fun y : ↥S => proj y.val) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U z
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ x))
    obtain ⟨hys,hxy⟩ := Set.mem_iUnion.mp hy
    refine ⟨⟨y,hys⟩,?_⟩
    change x / y ∈ U at hxy
    rw [← QuotientGroup.ker_mk' U] at hxy
    have h := MonoidHom.mem_ker.mp hxy
    rw [map_div,div_eq_one] at h
    exact h.symm
  letI : Finite (H ⧸ U) := Finite.of_surjective _ surj
  let n := Nat.card ((∀ j, C j) × (H ⧸ U))
  refine ⟨n,Nat.card_pos,?_⟩
  intro P
  have kill : ((fun j => bad j P), proj (loc P)) ^ n = (1 : (∀ j, C j) × (H ⧸ U)) :=
    pow_card_eq_one'
  constructor
  · intro j
    rw [map_pow]
    exact congrArg (fun z : (∀ j, C j) × (H ⧸ U) => z.1 j) kill
  · rw [← QuotientGroup.ker_mk' U]
    apply MonoidHom.mem_ker.mpr
    rw [map_pow,map_pow]
    exact congrArg Prod.snd kill
end Q484.Height



