import Q484.HeightFull.ActualVectorAtlasGlue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {S X D : Scheme.{0}} (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)

/-- The source cover can refine both summand charts. Only the output chart
determines which of the two families indexes a patch. -/
theorem glueLaw (d : Γ((I₀).toScheme,⊤)) (π : X ⟶ S)
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (base : D ⟶ S) {P Q : Type} (B : P → D.Opens) (C : Q → D.Opens)
    (cover : iSup (Sum.elim B C) = ⊤)
    (p : ∀ k, (B k).toScheme ⟶ U.toScheme) (q : ∀ l, (C l).toScheme ⟶ V.toScheme)
    (hp : ∀ k, p k ≫ U.ι = (B k).ι ≫ base)
    (hq : ∀ l, q l ≫ V.ι = (C l).ι ≫ base)
    (z : ∀ k, Γ((B k).toScheme,⊤)) (w : ∀ l, Γ((C l).toScheme,⊤))
    (left : ∀ k l (T : Scheme.{0}) (a : T ⟶ (B k).toScheme) (b : T ⟶ (B l).toScheme),
      a ≫ (B k).ι = b ≫ (B l).ι → a.appTop (z k) = b.appTop (z l))
    (right : ∀ k l (T : Scheme.{0}) (a : T ⟶ (C k).toScheme) (b : T ⟶ (C l).toScheme),
      a ≫ (C k).ι = b ≫ (C l).ι → a.appTop (w k) = b.appTop (w l))
    (cross : ∀ k l (T : Scheme.{0}) (a : T ⟶ (B k).toScheme) (b : T ⟶ (C l).toScheme),
      a ≫ (B k).ι = b ≫ (C l).ι → ∀ x : T ⟶ (I₀).toScheme,
      x ≫ (I₀).ι = (a ≫ p k) ≫ U.ι → b.appTop (w l) = a.appTop (z k) + x.appTop d) :
    ∃ m : D ⟶ X, m ≫ π = base ∧
      (∀ k, (B k).ι ≫ m = homOfVector (p k) (fun _ : Unit => z k) ≫ i) ∧
      (∀ l, (C l).ι ≫ m = homOfVector (q l) (fun _ : Unit => w l) ≫ j) := by
  let F : ∀ n : P ⊕ Q, (Sum.elim B C n).toScheme ⟶ X
    | .inl k => homOfVector (p k) (fun _ : Unit => z k) ≫ i
    | .inr l => homOfVector (q l) (fun _ : Unit => w l) ≫ j
  have mix (k : P) (l : Q) (T : Scheme.{0}) (a : T ⟶ (B k).toScheme)
      (b : T ⟶ (C l).toScheme) (h : a ≫ (B k).ι = b ≫ (C l).ι) :
      a ≫ F (.inl k) = b ≫ F (.inr l) := by
    refine crossChart U V d i j glue (p k) (q l) a b (z k) (w l) ?_ (cross k l T a b h)
    rw [Category.assoc,hp,← Category.assoc,h,Category.assoc,Category.assoc,hq]
  have agree : ∀ k l (T : Scheme.{0}) (a : T ⟶ (Sum.elim B C k).toScheme)
      (b : T ⟶ (Sum.elim B C l).toScheme),
      a ≫ (Sum.elim B C k).ι = b ≫ (Sum.elim B C l).ι → a ≫ F k = b ≫ F l := by
    rintro (k|k) (l|l) T a b h
    · refine sameChart U i (p k) (p l) a b (z k) (z l) ?_ (left k l T a b h)
      change a ≫ (B k).ι = b ≫ (B l).ι at h
      rw [Category.assoc,hp,← Category.assoc,h,Category.assoc,Category.assoc,hp]
    · exact mix k l T a b h
    · exact (mix l k T b a h.symm).symm
    · refine sameChart V j (q k) (q l) a b (w k) (w l) ?_ (right k l T a b h)
      change a ≫ (C k).ι = b ≫ (C l).ι at h
      rw [Category.assoc,hq,← Category.assoc,h,Category.assoc,Category.assoc,hq]
  obtain ⟨m,hm⟩ := Q484.Projection.Veronese.glue _ cover F agree
  refine ⟨m,?_,fun k => hm (.inl k),fun l => hm (.inr l)⟩
  apply Q484.Projection.Veronese.hom_ext _ cover
  intro n
  rw [← Category.assoc,hm]
  cases n with
  | inl k =>
    change (homOfVector (p k) (fun _ : Unit => z k) ≫ i) ≫ π = (B k).ι ≫ base
    rw [Category.assoc,← hi.w,← Category.assoc,homOfVector_over,hp]
  | inr l =>
    change (homOfVector (q l) (fun _ : Unit => w l) ≫ j) ≫ π = (C l).ι ≫ base
    rw [Category.assoc,← hj.w,← Category.assoc,homOfVector_over,hq]

#print axioms glueLaw
end
end Q484.HeightFull.ActualVectorAtlas
