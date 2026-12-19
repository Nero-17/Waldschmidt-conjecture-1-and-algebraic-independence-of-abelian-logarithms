import Q484.Crystal.ExceptionNeroSpecialN7LiftRead23

namespace Q484.Crystal.NeroFirstCopy

theorem specialN7GoodSpan23
    {k : Type} [Field k] {F F' : Type*} [Field F] [Field F']
    [Algebra k F] [Algebra k F']
    {E V : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    (read : E →ₗ[k] V) (basis : Module.Basis (Fin 2) k E)
    (cl : F →ₗ[k] V) (pull : F' →ₐ[k] F) (scale : F) (X' : F')
    (good : Submodule k F') (one : (1 : F') ∈ good) (negX : -X' ∈ good)
    (clT : good →ₗ[k] E)
    (hf₀ : clT ⟨1,one⟩ = basis 0) (hf₁ : clT ⟨-X',negX⟩ = basis 1)
    (p₀ : read (basis 0) = cl scale)
    (p₁ : read (basis 1) = cl (-pull X' * scale)) :
    let W := Submodule.span k ({1, -X'} : Set F')
    ∃ (h : W ≤ good) (u : (1 : F') ∈ W) (v : -X' ∈ W),
      let c := clT.comp (Submodule.inclusion h)
      c ⟨1,u⟩ = basis 0 ∧ c ⟨-X',v⟩ = basis 1 ∧
      ∀ g : W, read (c g) = cl (pull g.val * scale) := by
  intro W
  have h : W ≤ good := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · exact hx.symm ▸ one
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ negX
  refine ⟨h, Submodule.subset_span (by simp), Submodule.subset_span (by simp), hf₀, hf₁, ?_⟩
  rintro ⟨x,hx⟩
  change x ∈ Submodule.span k ({1, -X'} : Set F') at hx
  change read (clT ⟨x,h hx⟩) = cl (pull x * scale)
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases Set.mem_insert_iff.mp hy with hy | hy
    · subst y
      rw [hf₀, p₀, map_one, one_mul]
    · have e := Set.mem_singleton_iff.mp hy
      subst y
      rw [hf₁, p₁, map_neg]
  | zero =>
    change read (clT (0 : good)) = cl (pull 0 * scale)
    simp
  | add x y hx hy ihx ihy =>
    change read (clT ((⟨x,h hx⟩ : good) + ⟨y,h hy⟩)) = _
    rw [map_add, map_add, ihx, ihy, map_add, add_mul, map_add]
  | smul r x hx ih =>
    change read (clT (r • (⟨x,h hx⟩ : good))) = _
    rw [map_smul, map_smul, ih, map_smul, smul_mul_assoc, map_smul]

#print axioms specialN7GoodSpan23
end Q484.Crystal.NeroFirstCopy
