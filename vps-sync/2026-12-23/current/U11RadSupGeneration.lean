import Mathlib

namespace Q484.Mixed
open NumberField
open scoped Classical

/-- Reindex the actual radicals without replacing their compositum. -/
theorem u11RadSupGeneration {K Ω T : Type} [Field K] [Field Ω] [NumberField K]
    [Algebra K Ω] [Fintype T] (D : IntermediateField K Ω) (N : ℕ)
    (b c : T → 𝓞 K) (y : T → Ωˣ)
    (hy : ∀ i, (y i : Ω)^N = algebraMap K Ω ((b i : K) / (c i : K))) :
    let F := D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))
    let hDF : D ≤ F := le_sup_left
    letI : Algebra D F := (IntermediateField.inclusion hDF).toRingHom.toAlgebra
    let e := (Fintype.equivFin T).symm
    ∃ z : Fin (Fintype.card T) → F,
      (∀ i, (z i : Ω) = (y (e i) : Ω)) ∧
      (∀ i, z i ^ N = algebraMap D F (algebraMap K D ((b (e i) : K) / (c (e i) : K)))) ∧
      IntermediateField.adjoin D (Set.range z) = ⊤ := by
  intro F hDF
  letI : Algebra D F := (IntermediateField.inclusion hDF).toRingHom.toAlgebra
  let e := (Fintype.equivFin T).symm
  have mem (i : T) : (y i : Ω) ∈ F :=
    (show IntermediateField.adjoin K (Set.range (fun j => (y j : Ω))) ≤ F
      from le_sup_right) (IntermediateField.subset_adjoin K _ ⟨i,rfl⟩)
  let z : Fin (Fintype.card T) → F := fun i => ⟨y (e i),mem (e i)⟩
  let emb : F →ₐ[D] Ω := { F.val.toRingHom with commutes' := fun _ => rfl }
  refine ⟨z,fun _ => rfl,?_,?_⟩
  · intro i
    apply emb.injective
    rw [map_pow]
    exact hy (e i)
  · have image : emb '' Set.range z = Set.range (fun j => (y j : Ω)) := by
      ext a
      constructor
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨e i,rfl⟩
      · rintro ⟨j,rfl⟩
        obtain ⟨i,rfl⟩ := e.surjective j
        exact ⟨z i,⟨i,rfl⟩,rfl⟩
    have eq : ((IntermediateField.adjoin D (Set.range z)).map emb).restrictScalars K = F := by
      rw [IntermediateField.adjoin_map, image, IntermediateField.restrictScalars_adjoin_eq_sup]
    apply top_unique
    intro x _
    have hx : (x : Ω) ∈ ((IntermediateField.adjoin D (Set.range z)).map emb).restrictScalars K :=
      by rw [eq]; exact x.property
    change emb x ∈ (IntermediateField.adjoin D (Set.range z)).map emb at hx
    rw [IntermediateField.mem_map] at hx
    obtain ⟨a,ha,hax⟩ := hx
    exact (emb.injective hax) ▸ ha

#print axioms u11RadSupGeneration
end Q484.Mixed
