import N49RankSpecialize

namespace Q484.N49
open Matrix Module
noncomputable section
variable {F L : Type*} [Field F] [Field L]

def twoJetRows {I J C : Type*} (A : Matrix I C F) (B : Matrix J C F) :
    Matrix (I ⊕ J) C F := Matrix.of (Sum.elim A.row B.row)

private theorem twoJetSpan {I J C : Type*} (A : Matrix I C F) (B : Matrix J C F) :
    Submodule.span F (Set.range A.row) ≤
      Submodule.span F (Set.range (twoJetRows A B).row) := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Sum.inl i,rfl⟩

theorem twoJetRankStrict {I J C : Type*} [Fintype I] [Fintype J] [Fintype C]
    (A : Matrix I C F) (B : Matrix J C F) (i : J)
    (escape : B.row i ∉ Submodule.span F (Set.range A.row)) :
    A.rank < (twoJetRows A B).rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (twoJetSpan A B) ?_
  intro h
  apply escape
  apply h
  exact Submodule.subset_span ⟨Sum.inr i,rfl⟩

variable {ι : Type*} [Fintype ι] {I J : ι → Type*}
    [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    (a m n : ι → ℕ)
    (A : ∀ j, Matrix (I j) (Fin (a j)) F)
    (B : ∀ j, Matrix (J j) (Fin (a j)) F)

def twoJetCost (a m n : ι → ℕ) (ranks : ι → ℕ) : ℕ :=
  ∑ j, ranks j * (a j - min (a j) (m j * n j))

/-- Both layers use the same columns, block weights and specialization. -/
theorem n49TwoJetMinorEscape (σ : F →+* L)
    (one : twoJetCost a m n (fun j => (A j).rank) = 1)
    (j₀ : ι) (positive : min (a j₀) (m j₀ * n j₀) < a j₀)
    (i₀ : J j₀) (escape : (B j₀).row i₀ ∉ Submodule.span F (Set.range (A j₀).row)) :
    (∀ j, (A j).rank ≤ (twoJetRows (A j) (B j)).rank) ∧
    (A j₀).rank < (twoJetRows (A j₀) (B j₀)).rank ∧
    2 ≤ twoJetCost a m n (fun j => (twoJetRows (A j) (B j)).rank) ∧
    (∀ j, ((A j).map σ).rank = (A j).rank ∧
      (twoJetRows ((A j).map σ) ((B j).map σ)).rank = (twoJetRows (A j) (B j)).rank) ∧
    twoJetCost a m n (fun j => ((A j).map σ).rank) = 1 ∧
    2 ≤ twoJetCost a m n (fun j => (twoJetRows ((A j).map σ) ((B j).map σ)).rank) := by
  have mono (j : ι) : (A j).rank ≤ (twoJetRows (A j) (B j)).rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    exact Submodule.finrank_mono (twoJetSpan _ _)
  have strict := twoJetRankStrict (A j₀) (B j₀) i₀ escape
  have gain : twoJetCost a m n (fun j => (A j).rank) <
      twoJetCost a m n (fun j => (twoJetRows (A j) (B j)).rank) := by
    unfold twoJetCost
    exact Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_right _ (mono j))
      ⟨j₀, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_right strict (Nat.sub_pos_of_lt positive)⟩
  rw [one] at gain
  have transfer (j : ι) :
      (twoJetRows ((A j).map σ) ((B j).map σ)).rank = (twoJetRows (A j) (B j)).rank := by
    have h : twoJetRows ((A j).map σ) ((B j).map σ) =
        (twoJetRows (A j) (B j)).map σ := by
      ext i k
      cases i <;> rfl
    rw [h,rankSpecialize]
  refine ⟨mono,strict,gain,fun j => ⟨rankSpecialize σ _,transfer j⟩,?_,?_⟩
  · simp only [rankSpecialize]
    exact one
  · simp only [transfer]
    exact gain

/-- At N49Jets, after choosing the bases and before excluding higher contact,
instantiate n49TwoJetAtPoint with the actual two jet families A,B (all
copies share one plane per block), their dimensions a,m,n and the one
function-field evaluation ev at the transcendental point. Replace bad,
algebraicBad and ev with the exceptional locus and specialization from
the constant-rank open. Supply one from the remaining deficiency case,
and j₀, positive, i₀, escape from the separating derivative minor.
The incidence family locus, its containment certificate incidence and
the avoidance proof generic must be discharged by the actual generic
Grassmannian argument in N49Jets. Remove these bridge parameters and
recheck there. No order of contact is an input. -/
theorem n49TwoJetAtPoint {K : Type*} [Field K] [Algebra K L]
    (bad : Set L) (algebraicBad : ∀ y ∈ bad, IsAlgebraic K y)
    (ev : ∀ y : L, y ∉ bad → (F →+* L)) (x : L) (hx : Transcendental K x)
    (one : twoJetCost a m n (fun j => (A j).rank) = 1)
    (j₀ : ι) (positive : min (a j₀) (m j₀ * n j₀) < a j₀)
    (i₀ : J j₀) (escape : (B j₀).row i₀ ∉ Submodule.span F (Set.range (A j₀).row))
    (plane : ∀ j, Submodule L (Fin (a j) → L))
    (dims : ∀ j, finrank L (plane j) = min (a j) (m j * n j))
    (locus : Set (∀ j, Submodule L (Fin (a j) → L)))
    (incidence : ∀ (y : L) (hy : y ∉ bad) (P : ∀ j, Submodule L (Fin (a j) → L)),
      (∀ j, finrank L (P j) = min (a j) (m j * n j)) →
      2 ≤ twoJetCost a m n (fun j =>
        (twoJetRows ((A j).map (ev y hy)) ((B j).map (ev y hy))).rank) →
      (∀ j i, (twoJetRows ((A j).map (ev y hy)) ((B j).map (ev y hy))).row i ∈ P j) →
      P ∈ locus)
    (generic : plane ∉ locus) :
    ∃ h : x ∉ bad,
      let σ := ev x h
      twoJetCost a m n (fun j => ((A j).map σ).rank) = 1 ∧
      2 ≤ twoJetCost a m n (fun j => (twoJetRows ((A j).map σ) ((B j).map σ)).rank) ∧
      ∃ j i, (twoJetRows ((A j).map σ) ((B j).map σ)).row i ∉ plane j := by
  have h : x ∉ bad := fun hbad => hx (algebraicBad x hbad)
  obtain ⟨_,_,_,_,first,second⟩ :=
    n49TwoJetMinorEscape a m n A B (ev x h) one j₀ positive i₀ escape
  refine ⟨h,first,second,?_⟩
  by_contra! allRows
  exact generic (incidence x h plane dims second allRows)

#print axioms n49TwoJetMinorEscape
#print axioms n49TwoJetAtPoint
end
end Q484.N49
