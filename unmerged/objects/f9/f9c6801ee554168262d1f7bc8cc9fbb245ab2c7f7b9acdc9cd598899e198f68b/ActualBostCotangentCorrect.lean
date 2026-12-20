import Q484.HeightFull.ActualBostCotangentFour
import Q484.HeightFull.ActualBostCotangentOverlap
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} (b : Fin F.degree → L)
  {U : Bool → Over (Spec (.of K))} (σ : ∀ j, U j ⟶ Over.mk (fieldSpecMap K L))
  (r : ∀ j, U j ⟶ E.total) (t : ∀ j, U j ⟶ F.total)

theorem actualBostCotangentCorrect
    (mono : ∀ j (T : Over (Spec (.of K))) (a c : T ⟶ U j),
      a ≫ σ j = c ≫ σ j → (a ≫ r j) ≫ E.projection = (c ≫ r j) ≫ E.projection → a = c)
    {W : Over (Spec (.of K))} (l : W ⟶ U false) (m : W ⟶ U true)
    (z : Γ(W.left,⊤)) (base : l ≫ σ false = m ≫ σ true)
    (xy : l ≫ r false = (m ≫ r true) * (E.kernel W (fun _ => z)).toMul)
    (d : Fin F.degree → Γ(W.left,⊤))
    (rt : l ≫ t false = (m ≫ t true) * (F.kernel W d).toMul)
    {H : Type*} [AddCommGroup H] (δ : Γ(W.left,⊤) →+ H)
    (exactness : ∀ q, δ q = 0 → ∃ h k, l.left.appTop h - m.left.appTop k = q)
    (eq : ∀ n, δ (z * (l ≫ σ false).left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n))) = δ (d n))    (fac : ∀ (T : Over (Spec (.of K))) (a : T ⟶ U false) (c : T ⟶ U true),
      a ≫ σ false = c ≫ σ true → (a ≫ r false) ≫ E.projection = (c ≫ r true) ≫ E.projection →
      ∃ f : T ⟶ W, f ≫ l = a ∧ f ≫ m = c) :∃ t' : ∀ j, U j ⟶ F.total, (∀ j, t' j ≫ F.projection = t j ≫ F.projection) ∧ ∀ j k, ∃ (W : Over (Spec (.of K))) (l : W ⟶ U j) (m : W ⟶ U k) (z : Γ(W.left,⊤)),
      l ≫ r j = (m ≫ r k) * (E.kernel W (fun _ => z)).toMul ∧
      l ≫ t' j = (m ≫ t' k) * (F.kernel W (fun n => z * (l ≫ σ j).left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n)))).toMul ∧
      ∀ (T : Over (Spec (.of K))) (a : T ⟶ U j) (c : T ⟶ U k),
        a ≫ σ j = c ≫ σ k → (a ≫ r j) ≫ E.projection = (c ≫ r k) ≫ E.projection →
        ∃ f : T ⟶ W, f ≫ l = a ∧ f ≫ m = c := by
  obtain ⟨h,k,hk⟩ := actualBostCotangentGlue l.left.appTop m.left.appTop δ exactness d
    (fun n => (l ≫ σ false).left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n))) z eq
  let corr : ∀ j, Fin F.degree → Γ((U j).left,⊤) := fun j => by
    cases j
    · exact h
    · exact k
  let t' : ∀ j, U j ⟶ F.total := fun j => t j * (F.kernel (U j) (corr j)).toMul
  refine ⟨t',?_,actualBostCotangentFour b σ r t' mono l m z base xy ?_ fac⟩
  · intro j
    have zero := (F.exactness (U j) (F.kernel (U j) (corr j))).mpr ⟨_,rfl⟩
    exact (F.additive (U j) (Additive.ofMul (t j)) (F.kernel (U j) (corr j))).trans
      (congrArg Additive.toMul (by rw [zero,add_zero]; rfl))
  have left : l ≫ (F.kernel (U false) h).toMul = (F.kernel W (fun n => l.left.appTop (h n))).toMul :=
    congrArg Additive.toMul (F.natural l h)
  have right : m ≫ (F.kernel (U true) k).toMul = (F.kernel W (fun n => m.left.appTop (k n))).toMul :=
    congrArg Additive.toMul (F.natural m k)
  change l ≫ (t false * (F.kernel (U false) h).toMul) =
    (m ≫ (t true * (F.kernel (U true) k).toMul)) * _
  rw [MonObj.comp_mul,MonObj.comp_mul,left,right]
  exact actualBostCotangentOverlap F b (l ≫ σ false) _ _ z d
    (fun n => l.left.appTop (h n)) (fun n => m.left.appTop (k n)) rt hk

#print axioms actualBostCotangentCorrect
end Q484.HeightFull

