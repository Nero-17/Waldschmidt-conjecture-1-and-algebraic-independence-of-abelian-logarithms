import Q484.HeightFull.ActualBostCotangentPair
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} (b : Fin F.degree → L)
  {U : Bool → Over (Spec (.of K))} (σ : ∀ j, U j ⟶ Over.mk (fieldSpecMap K L))
  (r : ∀ j, U j ⟶ E.total) (t : ∀ j, U j ⟶ F.total)

theorem actualBostCotangentFour
    (mono : ∀ j (T : Over (Spec (.of K))) (a c : T ⟶ U j),
      a ≫ σ j = c ≫ σ j → (a ≫ r j) ≫ E.projection = (c ≫ r j) ≫ E.projection → a = c)
    {W : Over (Spec (.of K))} (l : W ⟶ U false) (m : W ⟶ U true)
    (z : Γ(W.left,⊤)) (base : l ≫ σ false = m ≫ σ true)
    (xy : l ≫ r false = (m ≫ r true) * (E.kernel W (fun _ => z)).toMul)
    (rt : l ≫ t false = (m ≫ t true) * (F.kernel W (fun n => z * (l ≫ σ false).left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n)))).toMul)
    (fac : ∀ (T : Over (Spec (.of K))) (a : T ⟶ U false) (c : T ⟶ U true),
      a ≫ σ false = c ≫ σ true → (a ≫ r false) ≫ E.projection = (c ≫ r true) ≫ E.projection →
      ∃ f : T ⟶ W, f ≫ l = a ∧ f ≫ m = c) :∀ j k, ∃ (W : Over (Spec (.of K))) (l : W ⟶ U j) (m : W ⟶ U k) (z : Γ(W.left,⊤)),
      l ≫ r j = (m ≫ r k) * (E.kernel W (fun _ => z)).toMul ∧
      l ≫ t j = (m ≫ t k) * (F.kernel W (fun n => z * (l ≫ σ j).left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n)))).toMul ∧
      ∀ (T : Over (Spec (.of K))) (a : T ⟶ U j) (c : T ⟶ U k),
        a ≫ σ j = c ≫ σ k → (a ≫ r j) ≫ E.projection = (c ≫ r k) ≫ E.projection →
        ∃ f : T ⟶ W, f ≫ l = a ∧ f ≫ m = c := by
  intro j k
  by_cases e : j = k
  · subst k
    refine ⟨U j,𝟙 _,𝟙 _,0,?_,?_,?_⟩
    · rw [show (fun _ : Fin E.degree => (0 : Γ((U j).left,⊤))) = 0 from rfl,map_zero]
      exact (mul_one _).symm
    · simp only [zero_mul]
      rw [show (fun _ : Fin F.degree => (0 : Γ((U j).left,⊤))) = 0 from rfl,map_zero]
      exact (mul_one _).symm
    · intro T a c h g
      exact ⟨a,Category.comp_id _,(Category.comp_id _).trans (mono j T a c h g)⟩
  cases j <;> cases k
  · exact False.elim (e rfl)
  · exact ⟨W,l,m,z,xy,rt,fac⟩
  · refine ⟨W,m,l,-z,?_,?_,?_⟩
    · rw [xy,show (fun _ : Fin E.degree => -z) = -(fun _ => z) from rfl,map_neg]
      exact (mul_inv_cancel_right _ _).symm
    · rw [rt,← base]
      simp only [neg_mul]
      rw [show (fun n => -(z * (l ≫ σ false).left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n)))) =
        -(fun n => z * (l ≫ σ false).left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n))) from rfl,map_neg]
      exact (mul_inv_cancel_right _ _).symm
    · intro T a c h g
      obtain ⟨f,hf,hg⟩ := fac T c a h.symm g.symm
      exact ⟨f,hg,hf⟩
  · exact False.elim (e rfl)

#print axioms actualBostCotangentFour
end Q484.HeightFull
