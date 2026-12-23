import Q484.Curve.StackedGraph
namespace Q484.Curve
open MvPolynomial
variable {F L J : Type*} [Field F] [Field L] [Algebra F L]
private theorem n49PivotUnit {n : ℕ} (M : Matrix (Fin n) (Fin n) L)
    (h : AlgebraicIndependent F (fun s : Fin n × Fin n => M s.1 s.2)) :
    IsUnit M.det := by
  let Xmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) F) :=
    Matrix.of fun i j => X (i,j)
  have evalDet (N : Matrix (Fin n) (Fin n) L) :
      aeval (fun s : Fin n × Fin n => N s.1 s.2) Xmat.det = N.det := by
    let f := (aeval (R := F) (fun s : Fin n × Fin n => N s.1 s.2)).toRingHom
    change f Xmat.det = _
    rw [RingHom.map_det]
    change (Xmat.map f).det = _
    congr 1
    ext i j
    simp [Xmat,f]
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have he : Xmat.det = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp h) (by rw [evalDet M,hz,map_zero])
  have ho := evalDet (1 : Matrix (Fin n) (Fin n) L)
  simp [he] at ho

theorem n49RawMinRows (a w : J → ℕ)
    (M : ∀ j, Matrix (Fin (w j)) (Fin (a j)) L)
    (h : AlgebraicIndependent F (fun s : Σ j, Fin (w j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2)) (j : J) :
    let rows := fun i : Fin (min (a j) (w j)) => M j (Fin.castLE (min_le_right _ _) i)
    LinearIndependent L rows ∧
      Submodule.span L (Set.range rows) = Submodule.span L (Set.range fun i => M j i) := by
  intro rows
  let r := Fin.castLE (min_le_right (a j) (w j))
  let c := Fin.castLE (min_le_left (a j) (w j))
  have hu : IsUnit ((M j).submatrix r c).det := by
    apply n49PivotUnit (F := F)
    have hj := h.comp (fun u : Fin (w j) × Fin (a j) =>
      (⟨j,u⟩ : Σ k, Fin (w k) × Fin (a k))) (by intro x y hxy; exact eq_of_heq (Sigma.mk.inj hxy).2)
    apply hj.comp (fun u : Fin (min (a j) (w j)) × Fin (min (a j) (w j)) =>
      (r u.1, c u.2))
    intro x y hxy
    exact Prod.ext (Fin.ext (congrArg (fun z => z.1.val) hxy))
      (Fin.ext (congrArg (fun z => z.2.val) hxy))
  let q : (Fin (a j) → L) →ₗ[L] (Fin (min (a j) (w j)) → L) :=
    { toFun := fun z i => z (c i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : LinearIndependent L rows :=
    LinearIndependent.of_comp q (Matrix.linearIndependent_rows_of_det_ne_zero hu.ne_zero)
  refine ⟨hi, le_antisymm (Submodule.span_mono ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨r i, rfl⟩
  · rcases le_total (a j) (w j) with ha | hw
    · have ht : Submodule.span L (Set.range rows) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hi, Fintype.card_fin, min_eq_left ha]
        simp
      rw [ht]
      exact le_top
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.val, by rw [min_eq_right hw]; exact i.isLt⟩, rfl⟩

#print axioms n49RawMinRows
end Q484.Curve
