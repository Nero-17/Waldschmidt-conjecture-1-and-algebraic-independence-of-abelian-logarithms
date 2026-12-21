import Q484.HeightFull.ActualUUVPatch
open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AffineSpace Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
variable {K : Type} [Field K] [Algebra K ℂ]
set_option quotPrecheck false
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)

theorem inverseUUVOrigin {X : D₀} [LocallyOfFiniteType X.hom]
    {A : D₀} [GrpObj A] {U V : A.left.Opens} (proj : X ⟶ A)
    (π : X.left ⟶ A.left) (hπ : proj.left = π) (i : 𝔸(Unit; U.toScheme) ⟶ X.left)
    (j : 𝔸(Unit; V.toScheme) ⟶ X.left)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (e : 𝟙_ D₀ ⟶ X) (m : X ⊗ X ⟶ X) (n : X ⟶ X)
    (o : (C₀).left ⟶ V.toScheme) (s : Γ(V.toScheme,⊤))
    (hs : o.appTop s = 0)
    (he : homOfVector o (fun _ : Unit => 0) ≫ j = (toUnit C₀ ≫ e).left)
    (nu : U.toScheme ⟶ U.toScheme)
    (p : (π ⁻¹ᵁ U).toScheme ⟶ U.toScheme)
    (t : Γ((π ⁻¹ᵁ U).toScheme,⊤))
    (readU : ∀ {T : Scheme.{0}} (a : T ⟶ (π ⁻¹ᵁ U).toScheme),
      homOfVector (a ≫ p) (fun _ : Unit => a.appTop t) ≫ i = a ≫ (π ⁻¹ᵁ U).ι)
    (negU : (π ⁻¹ᵁ U).ι ≫ n.left = homOfVector (p ≫ nu) (fun _ : Unit => -t) ≫ i)
    (B : (X ⊗ X).left.Opens)
    (hd : Dense (((lift (𝟙 X) n).left ⁻¹ᵁ B : X.left.Opens) : Set X.left))
    (c : Correction U V π (fst X X).left (snd X X).left B)
    (a b : B.toScheme ⟶ U.toScheme) (q : B.toScheme ⟶ V.toScheme)
    (ha : c.first = .inl a) (hb : c.secondInput = .inl b)
    {L M : Scheme.{0}} (d : B.toScheme ⟶ L) (w : L ⟶ M) (h : M ⟶ V.toScheme)
    (v : Γ(L,⊤)) (hq : q = d ≫ w ≫ h) (hv : c.value = d.appTop v)
    (zero : ∀ r : (C₀).left ⟶ L, (r ≫ w).appTop (h.appTop s) = 0 → r.appTop v = 0)
    (base : m ≫ proj = (fst X X ≫ proj) * (snd X X ≫ proj))
    (inv : n ≫ proj = proj⁻¹) (origin : o ≫ V.ι = (1 : C₀ ⟶ A).left)
    (z : Γ(B.toScheme,⊤)) (hc : Computes i j c z)
    (hadd : B.ι ≫ m.left = homOfVector q (fun _ : Unit => z) ≫ j) :
    ComplexTest (fun x : C₀ ⟶ X => plus m x (x ≫ n) = toUnit C₀ ≫ e) := by
  refine inverseUUVPatch π i j hi e m n o s hs he nu p t readU negU B hd c a b q ha hb ?_ ?_ z hc hadd
  · intro r hr
    rw [hv]
    apply zero (r ≫ d)
    rw [hq,← Category.assoc,← Category.assoc] at hr
    exact hr
  intro r x hr
  have eq : plus m x (x ≫ n) ≫ proj = 1 := by
    unfold plus
    rw [Category.assoc,base,MonObj.comp_mul,← Category.assoc,← Category.assoc (lift x (x ≫ n)),
      lift_fst,lift_snd,Category.assoc,inv,GrpObj.comp_inv,mul_inv_cancel]
  have eq' := congrArg (fun f => f.left) eq
  change ((lift x (x ≫ n)).left ≫ m.left) ≫ proj.left = (1 : C₀ ⟶ A).left at eq'
  rw [Category.assoc] at eq'
  have fac : q ≫ V.ι = B.ι ≫ m.left ≫ π := by
    rw [← Category.assoc,hadd,Category.assoc,← hj.w,← Category.assoc,homOfVector_over]
  apply (cancel_mono V.ι).mp
  rw [Category.assoc,fac,← Category.assoc,hr,origin,← hπ]
  exact eq'

#print axioms inverseUUVOrigin
end
end Q484.HeightFull.ActualVectorAtlas
