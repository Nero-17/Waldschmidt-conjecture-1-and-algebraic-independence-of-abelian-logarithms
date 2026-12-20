import Q484.SignedFull.MarkedFamilyPad
import Q484.SignedFull.MarkedFamilyReindex

namespace Q484.Criterion
open Q484.General Q484.Compression Q484.Tensor Q484.Spectral Q484.Smooth Matrix
variable {Core Rep H I : Type} [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {h m N s copies digits width chunks rep : ℕ} {cap budget tol : ℝ}
    {sample : Matrix (sliceWords m s × sliceEndpoint h m N s) (sliceEndpoint h m N s) ℂ}

set_option maxHeartbeats 2000000 in
theorem RegisterModel.cm_chunk_equiv
    (reg : RegisterModel H (Fin chunks × Fin rep) h m N s copies digits width cap budget tol sample) :
    RegisterModel H (Fin rep) h m N s (copies * chunks) digits width cap budget tol sample := by
  obtain ⟨blocks,change,right,left,model,h₁,h₂,h₃,h₄,h₅,he,hm⟩ := reg
  let split : Fin (copies * chunks) ≃ Fin copies × Fin chunks := finProdFinEquiv.symm
  let e : (Fin (copies * chunks) × Fin rep × H) ≃ (Fin copies × (Fin chunks × Fin rep) × H) :=
    { toFun := fun p => ((split p.1).1, ((split p.1).2,p.2.1),p.2.2)
      invFun := fun p => (split.symm (p.1,p.2.1.1),p.2.1.2,p.2.2)
      left_inv := by rintro ⟨a,i,k⟩; simp
      right_inv := by rintro ⟨a,⟨b,i⟩,k⟩; simp }
  let c := fun j b a => blocks j b (split a).1
  refine ⟨c,fun j b => (change j b).submatrix e e,right.submatrix e id,left.submatrix id e,
    model,fun j b k i l => h₁ j b (split k).1 i l,
    fun j b => (Matrix.rank_submatrix_le _ _ _).trans (h₂ j b),
    fun j b i l => h₃ j b (e i) (e l),fun i l => h₄ (e i) l,fun i l => h₅ i (e l),he,?_⟩
  have hblock (j : ℕ) (b : Fin 2) :
      (assignedBlocks (repeatedInput (Fin chunks × Fin rep) (blocks j b)) + change j b).submatrix e e =
        assignedBlocks (repeatedInput (Fin rep) (c j b)) + (change j b).submatrix e e := by
    ext ⟨x,i,k⟩ ⟨y,i',k'⟩ : 1
    obtain ⟨⟨a,d⟩,rfl⟩ := split.symm.surjective x
    obtain ⟨⟨a',d'⟩,rfl⟩ := split.symm.surjective y
    by_cases ha : a = a' <;> by_cases hd : d = d' <;>
      simp [e,c,assignedBlocks,repeatedInput,Matrix.kroneckerMap_apply,Matrix.one_apply,
        split.symm.injective.eq_iff,ha,hd]
  intro u
  rw [← hm u,gaugeEndpoints_reindex e]
  simp only [hblock]

theorem RegisterModel.cm_chunks
    (reg : RegisterModel H I h m N s copies digits width cap budget tol sample)
    (hi : Fintype.card I ≤ chunks * rep) (hcap : 2 / (2 : ℝ)^digits ≤ cap) (hb : 0 ≤ budget) :
    RegisterModel H (Fin rep) h m N s (copies * chunks) digits width cap budget tol sample := by
  let ei : I ↪ (Fin chunks × Fin rep) :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hi)).some
  exact (reg.cm_pad (Function.Embedding.refl H) ei (Function.Embedding.refl (Fin copies))
    le_rfl hcap hb).cm_chunk_equiv

theorem RegisterModel.cm_uniform {H₀ A V C R width' : ℕ}
    (reg : RegisterModel H I h m N s copies digits width cap budget tol sample)
    (hh : Fintype.card H = H₀) (ha : copies ≤ A) (hv : copies * Fintype.card I ≤ V)
    (hshape : ∀ a b : ℕ, a ≤ A → a * b ≤ V →
      ∃ chunks : ℕ, 0 < chunks ∧ a * chunks ≤ C ∧ b ≤ chunks * R)
    (hw : width ≤ width') (hcap : 2 / (2 : ℝ)^digits ≤ cap) (hb : 0 ≤ budget) :
    RegisterModel (Fin H₀) (Fin R) h m N s C digits width' cap budget tol sample := by
  obtain ⟨chunks,_,hc,hi⟩ := hshape _ _ ha hv
  have r := reg.cm_chunks (chunks := chunks) (rep := R) hi hcap hb
  have p := r.cm_pad (Function.Embedding.refl H) (Function.Embedding.refl (Fin R))
    (Fin.castLEEmb hc) hw hcap hb
  exact p.cm_reindex (Fintype.equivFinOfCardEq hh).symm (Equiv.refl _) le_rfl

end Q484.Criterion
