import Q484.HeightFull.ActualBostCotangentPull
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} (b : Fin F.degree → L)
  {U : Bool → Over (Spec (.of K))} (σ : ∀ j, U j ⟶ Over.mk (fieldSpecMap K L))
  (r : ∀ j, U j ⟶ E.total) (t : ∀ j, U j ⟶ F.total)

theorem actualBostCotangentPair (hd : E.degree = 1)
    (pair : ∀ j k, ∃ (W : Over (Spec (.of K))) (l : W ⟶ U j) (m : W ⟶ U k) (z : Γ(W.left,⊤)),
      l ≫ r j = (m ≫ r k) * (E.kernel W (fun _ => z)).toMul ∧
      l ≫ t j = (m ≫ t k) * (F.kernel W (fun n => z * (l ≫ σ j).left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n)))).toMul ∧
      ∀ (T : Over (Spec (.of K))) (a : T ⟶ U j) (c : T ⟶ U k),
        a ≫ σ j = c ≫ σ k → (a ≫ r j) ≫ E.projection = (c ≫ r k) ≫ E.projection →
        ∃ f : T ⟶ W, f ≫ l = a ∧ f ≫ m = c)
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : T ⟶ E.total) (y w : T ⟶ F.total)
    (hy : actualBostLocal b σ r t s x y) (hw : actualBostLocal b σ r t s x w) : y = w := by
  refine actualBostLocalSingle b σ r t s ?_ x y w hy hw
  intro j k a c v ha hc h
  obtain ⟨W,l,m,z,xy,rt,fac⟩ := pair j k
  have eq : (a ≫ r j) ≫ E.projection = (c ≫ r k) ≫ E.projection := by
    have zero := (E.exactness T (E.kernel T (fun _ => v))).mpr ⟨_,rfl⟩
    rw [h]
    exact (E.additive T (Additive.ofMul (c ≫ r k)) (E.kernel T (fun _ => v))).trans
      (congrArg Additive.toMul (by rw [zero,add_zero]; rfl))
  obtain ⟨f,fl,fm⟩ := fac T a c (ha.trans hc.symm) eq
  have g := actualBostCotangentPull b hd (l ≫ σ j) _ _ _ _ z xy rt f v
  rw [← Category.assoc f l,← Category.assoc f m,fl,fm] at g
  simp only [← Category.assoc,fl,fm,ha] at g
  exact g h

#print axioms actualBostCotangentPair
end Q484.HeightFull

