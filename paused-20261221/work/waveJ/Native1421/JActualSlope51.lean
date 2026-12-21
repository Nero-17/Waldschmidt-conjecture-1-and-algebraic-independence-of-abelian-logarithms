import JActualOrient51
namespace Q484.Perimeter
noncomputable section
def depth51 (O : ℝ × ℝ) (t : ℝ) (P : ℝ × ℝ) := P.1-O.1+t*(P.2-O.2)
def slope51 (O : ℝ × ℝ) (t : ℝ) (P : ℝ × ℝ) := (P.2-O.2)/depth51 O t P

private theorem onRay51 (O A B : ℝ × ℝ) (t : ℝ)
    (hA : 0 < depth51 O t A) (hB : 0 < depth51 O t B)
    (he : slope51 O t A = slope51 O t B) (hle : depth51 O t A ≤ depth51 O t B) :
    A ∈ segment ℝ O B := by
  have hy := (div_eq_div_iff hA.ne' hB.ne').mp (show
    (A.2-O.2)/depth51 O t A = (B.2-O.2)/depth51 O t B from he)
  have hx : (A.1-O.1)*depth51 O t B = (B.1-O.1)*depth51 O t A := by
    unfold depth51 at hy ⊢
    linear_combination -t * hy
  refine ⟨1-depth51 O t A/depth51 O t B,depth51 O t A/depth51 O t B,
    sub_nonneg.mpr ((div_le_one hB).mpr hle),div_nonneg hA.le hB.le,sub_add_cancel _ _,?_⟩
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    field_simp [hB.ne'] <;> linarith only [hx]
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    field_simp [hB.ne'] <;> linarith only [hy]

theorem slopeInj51 (S : Set (ℝ × ℝ)) (O : ℝ × ℝ) (t : ℝ) (ho : O ∈ S)
    (hpos : ∀ A ∈ S, A ≠ O → 0 < depth51 O t A)
    (minimal : ∀ A ∈ S, A ∉ convexHull ℝ (S \ {A})) :
    Set.InjOn (slope51 O t) (S \ {O}) := by
  have exclude (A B : ℝ × ℝ) (ha : A ∈ S \ {O}) (hb : B ∈ S \ {O})
      (hne : A ≠ B) (he : slope51 O t A = slope51 O t B)
      (hle : depth51 O t A ≤ depth51 O t B) : False := by
    have hs := onRay51 O A B t (hpos A ha.1 ha.2) (hpos B hb.1 hb.2) he hle
    apply minimal A ha.1
    exact (convex_convexHull ℝ (S \ {A})).segment_subset
      (subset_convexHull ℝ _ ⟨ho, Ne.symm (show A ≠ O from ha.2)⟩)
      (subset_convexHull ℝ _ ⟨hb.1,hne.symm⟩) hs
  intro A ha B hb he
  by_contra hne
  rcases le_total (depth51 O t A) (depth51 O t B) with h | h
  · exact exclude A B ha hb hne he h
  · exact exclude B A hb ha (fun e => hne e.symm) he.symm h

theorem slopeTurn51 {O A B : ℝ × ℝ} {t : ℝ}
    (ha : 0 < depth51 O t A) (hb : 0 < depth51 O t B)
    (hlt : slope51 O t A < slope51 O t B) : 0 < turn51 O A B := by
  unfold slope51 at hlt
  have h := (div_lt_div_iff₀ ha hb).mp hlt
  unfold depth51 at h
  unfold turn51
  linarith only [h]
end
end Q484.Perimeter
