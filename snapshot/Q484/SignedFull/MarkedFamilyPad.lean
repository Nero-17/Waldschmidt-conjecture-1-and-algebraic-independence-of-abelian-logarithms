import Q484.Criterion.RegisterModel
import Q484.Spectral.ReindexGauge

namespace Q484.Criterion
open Q484.General Q484.Compression Q484.Tensor Q484.Spectral Q484.Smooth Matrix
variable {Core Rep H I : Type} [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {h m N s copies digits width : ℕ} {cap budget tol : ℝ}
    {sample : Matrix (sliceWords m s × sliceEndpoint h m N s) (sliceEndpoint h m N s) ℂ}


private theorem cm_pad_bound {X Y Z W : Type} [Fintype X] [Fintype Y] [DecidableEq Z] [DecidableEq W]
    (e : X ↪ Z) (f : Y ↪ W) (M : Matrix X Y ℂ)
    (P : ℂ → Prop) (zero : P 0) (bound : ∀ i j, P (M i j)) (i : Z) (j : W) :
    P (padMatrix e f M i j) := by
  by_cases hi : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hi
    by_cases hj : j ∈ Set.range f
    · obtain ⟨l,rfl⟩ := hj
      rw [padMatrix_apply]
      exact bound k l
    · rw [padMatrix_zero_col _ _ _ _ _ hj]
      exact zero
  · rw [padMatrix_zero_row _ _ _ _ _ hi]
    exact zero

private theorem cm_pad_chain {X Y Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (e : X ↪ Y) (A : ℕ → Matrix X X ℂ) (B : ℕ → Matrix Y Y ℂ)
    (ha : ∀ j i k, B j i (e k) = padMatrix e e (A j) i (e k))
    (n : ℕ) (L : Matrix Z X ℂ) (R : Matrix X Z ℂ) :
    let f := Function.Embedding.refl Z
    padMatrix f e L * gaugeProduct B n * padMatrix e f R = L * gaugeProduct A n * R := by
  intro f
  have proj (j : ℕ) (C : Matrix X Z ℂ) :
      B j * padMatrix e f C = padMatrix e f (A j * C) := by
    rw [← padMatrix_mul e e f]
    ext i k : 1
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hl
      rw [ha]
    · rw [padMatrix_zero_row _ _ _ _ _ hl,mul_zero,mul_zero]
  have aux : gaugeProduct B n * padMatrix e f R = padMatrix e f (gaugeProduct A n * R) := by
    induction n with
    | zero => simp [gaugeProduct]
    | succ n ih => rw [gaugeProduct,gaugeProduct,Matrix.mul_assoc,ih,proj,Matrix.mul_assoc]
  rw [Matrix.mul_assoc,aux,padMatrix_mul,Matrix.mul_assoc]
  ext i j : 1
  exact padMatrix_apply f f _ i j

set_option maxHeartbeats 3500000 in
theorem RegisterModel.cm_pad {copies' width' : ℕ}
    (reg : RegisterModel H I h m N s copies digits width cap budget tol sample)
    (eh : H ↪ Core) (ei : I ↪ Rep) (ea : Fin copies ↪ Fin copies') (hw : width ≤ width')
    (hcap : 2 / (2 : ℝ)^digits ≤ cap) (hb : 0 ≤ budget) :
    RegisterModel Core Rep h m N s copies' digits width' cap budget tol sample := by
  classical
  obtain ⟨blocks,change,right,left,model,h₁,h₂,h₃,h₄,h₅,he,hm⟩ := reg
  let e : (Fin copies × (I × H)) ↪ (Fin copies' × (Rep × Core)) :=
    ⟨fun p => (ea p.1,ei p.2.1,eh p.2.2), by
      rintro ⟨a,i,k⟩ ⟨a',i',k'⟩ h
      simpa [ea.injective.eq_iff,ei.injective.eq_iff,eh.injective.eq_iff] using h⟩
  let f := Function.Embedding.refl (EndIndex (m*s) (Fintype.card (sliceData h m N s)))
  let c := fun j b (a : Fin copies') =>
    if ha : ∃ z, ea z = a then padMatrix eh eh (blocks j b ha.choose) else 0
  have cz : EntryRange digits cap 0 := ⟨by simpa using hcap,by simp⟩
  have cb (j b a) : c j b (ea a) = padMatrix eh eh (blocks j b a) := by
    have ha : ∃ z, ea z = ea a := ⟨a,rfl⟩
    simp only [c,dif_pos ha,ea.injective ha.choose_spec]
  refine ⟨c,fun j b => padMatrix e e (change j b),padMatrix e f right,padMatrix f e left,
    model,?_,?_,?_,?_,?_,he,?_⟩
  · intro j b a k l
    unfold c
    split
    · exact cm_pad_bound eh eh _ _ cz (h₁ j b _) k l
    · exact cz
  · intro j b
    rw [rank_padMatrix]
    exact (h₂ j b).trans hw
  · exact fun j b => cm_pad_bound e e _ (fun z => ‖z‖ ≤ budget) (by simpa using hb) (h₃ j b)
  · exact cm_pad_bound e f _ _ cz h₄
  · exact cm_pad_bound f e _ _ cz h₅
  · intro u
    rw [← hm u]
    apply congrArg (fun M : Matrix _ _ ℂ => M (sliceOutput h m N s u) (sliceInput h m N s u))
    apply cm_pad_chain e
    intro j a k
    dsimp only
    have em (a i k) : e (a,i,k) = (ea a,ei i,eh k) := rfl
    by_cases ha : a ∈ Set.range e
    · obtain ⟨⟨a₀,i₀,k₀⟩,rfl⟩ := ha
      rcases k with ⟨a₁,i₁,k₁⟩
      rw [Matrix.add_apply,padMatrix_apply,padMatrix_apply,Matrix.add_apply]
      simp [em,assignedBlocks,repeatedInput,Matrix.kroneckerMap_apply,Matrix.one_apply,
        cb,padMatrix_apply,ei.injective.eq_iff,ea.injective.eq_iff]
    · rw [Matrix.add_apply,padMatrix_zero_row _ _ _ _ _ ha,padMatrix_zero_row _ _ _ _ _ ha,add_zero]
      rcases a with ⟨a₀,i₀,k₀⟩
      rcases k with ⟨a₁,i₁,k₁⟩
      by_cases heq : a₀ = ea a₁
      · subst a₀
        by_cases hi : i₀ = ei i₁
        · subst i₀
          have hk : k₀ ∉ Set.range eh := by
            rintro ⟨z,rfl⟩
            exact ha ⟨(a₁,i₁,z),rfl⟩
          simp [em,assignedBlocks,repeatedInput,Matrix.kroneckerMap_apply,cb,padMatrix_zero_row _ _ _ _ _ hk]
        · simp [em,assignedBlocks,repeatedInput,Matrix.kroneckerMap_apply,Matrix.one_apply,hi]
      · simp [em,assignedBlocks,heq]
end Q484.Criterion
