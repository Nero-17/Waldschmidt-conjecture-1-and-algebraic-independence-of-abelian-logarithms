import JActualHeightMarkedGamma
namespace Q484.Height

theorem actualMarkedMultiple {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [CompactSpace H]
    {J : Type*} [Finite J] {C : J → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Finite (C j)]
    (bad : ∀ j, G →+ C j) (loc : G →+ H)
    (U : AddSubgroup H) (ho : IsOpen (U : Set H)) :
    ∃ n : ℕ, 0 < n ∧ ∀ P : G, (∀ j, bad j (n • P) = 0) ∧ loc (n • P) ∈ U := by
  classical
  let V := fun y : H => {x : H | x - y ∈ U}
  have op (y : H) : IsOpen (V y) := ho.preimage (continuous_id.sub continuous_const)
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover V op (by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,show x - x ∈ U by simp⟩)
  let proj := QuotientAddGroup.mk' U
  have surj : Function.Surjective (fun y : ↥S => proj y.val) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective U z
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ x))
    obtain ⟨hys,hxy⟩ := Set.mem_iUnion.mp hy
    refine ⟨⟨y,hys⟩,?_⟩
    change x - y ∈ U at hxy
    rw [← QuotientAddGroup.ker_mk' U] at hxy
    have h := AddMonoidHom.mem_ker.mp hxy
    rw [map_sub,sub_eq_zero] at h
    exact h.symm
  letI : Finite (H ⧸ U) := Finite.of_surjective _ surj
  let n := Nat.card ((∀ j, C j) × (H ⧸ U))
  refine ⟨n,Nat.card_pos,?_⟩
  intro P
  have kill : n • ((fun j => bad j P), proj (loc P)) = (0 : (∀ j, C j) × (H ⧸ U)) :=
    card_nsmul_eq_zero'
  constructor
  · intro j
    rw [map_nsmul]
    exact congrArg (fun z : (∀ j, C j) × (H ⧸ U) => z.1 j) kill
  · rw [← QuotientAddGroup.ker_mk' U]
    apply AddMonoidHom.mem_ker.mpr
    rw [map_nsmul,map_nsmul]
    exact congrArg Prod.snd kill
end Q484.Height
