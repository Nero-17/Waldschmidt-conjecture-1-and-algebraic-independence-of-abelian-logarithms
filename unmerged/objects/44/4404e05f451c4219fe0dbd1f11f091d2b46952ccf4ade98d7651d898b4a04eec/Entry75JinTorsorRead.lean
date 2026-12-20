import Q484.JointCrystal.Entry75JinRigidRead
import Q484.HeightFull.LineComplement
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {L : Type} [Field L] (C : AbelianVariety L)
  {T H : Over (Spec (.of L))} [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
  [GrpObj H] [IsCommMonObj H]
  (i : T ⟶ H) [Mono i] [IsMonHom i] (p : H ⟶ C.variety) [IsMonHom p]
  (ker : ∀ U (f : U ⟶ H), f ≫ p = 1 → ∃ b, b ≫ i = f)

theorem entry75JinTorsorSection (n : C.variety ⟶ C.variety)
    (E : Over C.variety.left) (zero : C.variety.left ⟶ E.left)
    (j : Over.mk p.left ⟶ E) [IsOpenImmersion j.left]
    (complement : Set.range j.left = (Set.range zero)ᶜ)
    (t : C.variety.left ⟶ E.left) (hov : t ≫ E.hom = n.left)
    (away : ∀ x, t x ∉ Set.range zero) :
    ∃ s : C.variety ⟶ H, s ≫ p = n ∧ s.left ≫ j.left = t := by
  have hr : Set.range t ⊆ Set.range j.left := by
    rw [complement]
    rintro _ ⟨x,rfl⟩
    exact away x
  let f := IsOpenImmersion.lift j.left t hr
  have hf : f ≫ j.left = t := IsOpenImmersion.lift_fac _ _ _
  have h : f ≫ p.left = n.left := by
    change f ≫ (Over.mk p.left).hom = n.left
    rw [← Over.w j,← Category.assoc,hf,hov]
  have hw : f ≫ H.hom = C.variety.hom := by
    rw [← Over.w p,← Category.assoc,h,Over.w n]
  exact ⟨Over.homMk f hw,Over.OverMorphism.ext h,hf⟩

include ker in
theorem entry75JinTorsorRead {A B M : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup M] [Module L M]
    (N : ℕ) (π : B →+ A) (κ : π.ker ≃+ Additive Lˣ)
    (a : A ≃+ schemePoints C.variety (fieldSource L))
    (b : schemePoints H (fieldSource L) ≃+ B)
    (proj : ∀ y, (a (π (b y))).toMul = y.toMul ≫ p)
    (n : C.variety ⟶ C.variety) [IsMonHom n]
    (hn : ∀ x, (a x).toMul ≫ n = (a (N • x)).toMul)
    (E : Over C.variety.left) (zero : C.variety.left ⟶ E.left)
    (j : Over.mk p.left ⟶ E) [IsOpenImmersion j.left]
    (complement : Set.range j.left = (Set.range zero)ᶜ)
    (t : C.variety.left ⟶ E.left) (hov : t ≫ E.hom = n.left)
    (away : ∀ x, t x ∉ Set.range zero)
    (v : M) (raw : M → (Spec (.of L) ⟶ E.left))
    (axis : ∀ l : Lˣ, (b.symm (κ.symm (Additive.ofMul l)).val).toMul.left ≫ j.left =
      raw ((l : L) • v))
    (g : A → Lˣ) (f : killedBy N A → M)
    (read : ∀ x : killedBy N A, (a x.val).toMul.left ≫ t = raw (f x))
    (divisor : ∀ x : killedBy N A, (g x.val : L) • f x = v) :
    ∃ (u : A →+ B) (h : ∀ x, π (u x) = N • x), ∀ x : killedBy N A,
      (κ ⟨u x.val,by change π (u x.val) = 0; rw [h]; exact x.property⟩).toMul =
        g 0 / g x.val := by
  obtain ⟨s,hs,hj⟩ := entry75JinTorsorSection C p n E zero j complement t hov away
  letI : IsMonHom (s ≫ p) := hs.symm ▸ (inferInstance : IsMonHom n)
  have base (x : A) : π (b (Additive.ofMul ((a x).toMul ≫ s))) = N • x := by
    apply a.injective
    apply Additive.toMul.injective
    rw [proj]
    change ((a x).toMul ≫ s) ≫ p = _
    rw [Category.assoc,hs,hn]
  apply entry75JinRigidRead C i p ker N π κ a b s g base
  intro x
  apply Additive.toMul.symm.injective
  change κ _ = Additive.ofMul ((g x.val)⁻¹)
  apply κ.symm.injective
  rw [κ.symm_apply_apply]
  apply Subtype.ext
  apply b.symm.injective
  rw [b.symm_apply_apply]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply (cancel_mono j.left).mp
  change ((a x.val).toMul.left ≫ s.left) ≫ j.left = _
  rw [Category.assoc,hj,read,axis]
  apply congrArg raw
  rw [← divisor x,← mul_smul,Units.inv_mul,one_smul]

#print axioms entry75JinTorsorRead

open AlgebraicGeometry.AffineSpace
theorem entry75JinLocalUnit {X Y : Scheme.{0}} (E : Over Y)
    (zero : Y ⟶ E.left) (hz : zero ≫ E.hom = 𝟙 Y) (t : X ⟶ E.left)
    (charts : ∀ x : X, ∃ (U : X.Opens) (y : U.toScheme), U.ι y = x ∧
      ∃ (V : Y.Opens) (e : 𝔸(Unit; V.toScheme) ⟶ E.left), IsOpenImmersion e ∧
        e ≫ E.hom = (𝔸(Unit; V.toScheme) ↘ V.toScheme) ≫ V.ι ∧
        homOfVector (𝟙 V.toScheme) (fun _ : Unit => 0) ≫ e = V.ι ≫ zero ∧
        ∃ (f : U.toScheme ⟶ V.toScheme) (r : Γ(U.toScheme, ⊤)), IsUnit r ∧
          U.ι ≫ t = homOfVector f (fun _ : Unit => r) ≫ e) :
    ∀ x : X, t x ∉ Set.range zero := by
  intro x
  obtain ⟨U,y,rfl,V,e,he,base,h0,f,r,hr,ht⟩ := charts x
  rintro ⟨z,hz'⟩
  have hy : z = V.ι (f y) := by
    calc
      z = (zero ≫ E.hom) z := by rw [hz]; rfl
      _ = (U.ι ≫ t ≫ E.hom) y := congrArg E.hom hz'
      _ = V.ι (f y) := by
        rw [← Category.assoc,ht,Category.assoc,base,← Category.assoc,homOfVector_over]
        rfl
  subst z
  have eq : homOfVector f (fun _ : Unit => r) y =
      homOfVector (𝟙 V.toScheme) (fun _ : Unit => 0) (f y) := by
    apply e.isOpenEmbedding.injective
    exact (congrArg (fun k : U.toScheme ⟶ E.left => k y) ht.symm).trans
      (hz'.symm.trans (congrArg (fun k : V.toScheme ⟶ E.left => k (f y)) h0.symm))
  let O := (𝔸(Unit; V.toScheme)).basicOpen (coord V.toScheme ())
  have h : homOfVector f (fun _ : Unit => r) y ∈ O := by
    change y ∈ homOfVector f (fun _ : Unit => r) ⁻¹ᵁ O
    unfold O
    rw [Scheme.preimage_basicOpen_top,homOfVector_appTop_coord,Scheme.basicOpen_of_isUnit _ hr]
    trivial
  rw [eq] at h
  change f y ∈ homOfVector (𝟙 V.toScheme) (fun _ : Unit => 0) ⁻¹ᵁ O at h
  unfold O at h
  rw [Scheme.preimage_basicOpen_top,homOfVector_appTop_coord,Scheme.basicOpen_zero] at h
  exact h

#print axioms entry75JinLocalUnit
end
end Q484.JointCrystal

