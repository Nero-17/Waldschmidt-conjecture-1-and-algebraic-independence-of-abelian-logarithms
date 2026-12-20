import Q484.HeightFull.ActualBostCotangentActual
import Q484.HeightFull.ActualBostCotangentCocycle
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A}
  {U : Bool → Over (Spec (.of K))} (σ : ∀ j, U j ⟶ Over.mk (fieldSpecMap K L))
  (r : ∀ j, U j ⟶ E.total) (t : ∀ j, U j ⟶ F.total)

variable [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem n7ActualSpanGeometry
    (mono : ∀ j (T : Over (Spec (.of K))) (a c : T ⟶ U j),
      a ≫ σ j = c ≫ σ j → (a ≫ r j) ≫ E.projection = (c ≫ r j) ≫ E.projection → a = c)
    {W : Over (Spec (.of K))} (l : W ⟶ U false) (m : W ⟶ U true)
    (z : Γ(W.left,⊤)) (base : l ≫ σ false = m ≫ σ true)
    (xy : l ≫ r false = (m ≫ r true) * (E.kernel W (fun _ => z)).toMul)
    (d : Fin F.degree → Γ(W.left,⊤))
    (rt : l ≫ t false = (m ≫ t true) * (F.kernel W d).toMul)
    {H : Type*} [AddCommGroup H] (δ : Γ(W.left,⊤) →+ H)
    (exactness : ∀ q, δ q = 0 → ∃ h k, l.left.appTop h - m.left.appTop k = q)
    (vanish : ∀ h k, δ (l.left.appTop h - m.left.appTop k) = 0)
    (fac : ∀ (T : Over (Spec (.of K))) (a : T ⟶ U false) (c : T ⟶ U true),
      a ≫ σ false = c ≫ σ true → (a ≫ r false) ≫ E.projection = (c ≫ r true) ≫ E.projection →
      ∃ f : T ⟶ W, f ≫ l = a ∧ f ≫ m = c)
    (hd : E.degree = 1) (hr : ∀ j, t j ≫ F.projection = r j ≫ E.projection)
    (g : ∀ j, U j ⟶ actualArrowTest L A.variety) [∀ j, IsOpenImmersion (g j).left]
    (cover : ∀ z : (actualArrowTest L A.variety).left, ∃ j, z ∈ Set.range (g j).left)
    (hg : ∀ j, g j ≫ actualArrowFirst L A.variety = r j ≫ E.projection)
    (hs : ∀ j, g j ≫ actualArrowSecond L A.variety = σ j)
    (v : L → H)
    (scale : ∀ a, δ (z * (l ≫ σ false).left.appTop ((Scheme.ΓSpecIso (.of L)).inv a)) = v a) :
    ∃ w : Fin F.degree → H, ∀ b : Fin F.degree → L, (v ∘ b = w) ↔
      ∃ u : ActualArrowOver E F L, actualBostAll u b := by
  refine ⟨δ ∘ d, fun b => ⟨fun eq => ?_, ?_⟩⟩
  · exact (actualBostCotangentActual b σ r t mono l m z base xy d rt δ exactness
      (fun i => (scale (b i)).trans (congrFun eq i)) fac hd hr g cover hg hs).exists
  rintro ⟨u,hu⟩
  have diff (j : Bool) : ∃ h : Fin F.degree → Γ((U j).left,⊤),
      u.app (σ j) (r j) = t j * (F.kernel (U j) h).toMul := by
    have zero : F.project (U j) (Additive.ofMul (u.app (σ j) (r j)) - Additive.ofMul (t j)) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg Additive.ofMul ((u.proj (σ j) (r j)).trans (hr j).symm)
    obtain ⟨h,hh⟩ := (F.exactness (U j) _).mp zero
    refine ⟨h,?_⟩
    rw [hh]
    apply Additive.ofMul.injective
    change Additive.ofMul (u.app (σ j) (r j)) = Additive.ofMul (t j) +
      (Additive.ofMul (u.app (σ j) (r j)) - Additive.ofMul (t j))
    abel
  obtain ⟨h,hx⟩ := diff false
  obtain ⟨k,hy⟩ := diff true
  have left : l ≫ (F.kernel (U false) h).toMul = (F.kernel W (fun i => l.left.appTop (h i))).toMul :=
    congrArg Additive.toMul (F.natural l h)
  have right : m ≫ (F.kernel (U true) k).toMul = (F.kernel W (fun i => m.left.appTop (k i))).toMul :=
    congrArg Additive.toMul (F.natural m k)
  have e := actualBostCotangentCocycle (l ≫ σ false) u hu (l ≫ r false) (m ≫ r true)
    (l ≫ t false) (m ≫ t true) z d (fun i => l.left.appTop (h i)) (fun i => m.left.appTop (k i))
    xy rt (by rw [← u.natural,hx,MonObj.comp_mul,left])
    (by rw [base,← u.natural,hy,MonObj.comp_mul,right])
  funext i
  have hi := congrArg δ (congrFun e i)
  simp only [Pi.add_apply,map_add,scale] at hi
  have eq : δ (l.left.appTop (h i)) = δ (m.left.appTop (k i)) :=
    sub_eq_zero.mp (by rw [← map_sub,vanish])
  rw [eq,add_comm (δ (m.left.appTop (k i)))] at hi
  exact (add_right_cancel hi).symm

#print axioms n7ActualSpanGeometry
end Q484.HeightFull
