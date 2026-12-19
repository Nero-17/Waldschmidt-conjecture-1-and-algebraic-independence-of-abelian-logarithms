import Q484.JointCrystal.Entry75JinCharacter
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height AffineSpace
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {L : Type} [Field L] (C : AbelianVariety L)
  {T H : Over (Spec (.of L))} [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
  [GrpObj H] [IsCommMonObj H]
  (i : T ⟶ H) [Mono i] [IsMonHom i] (p : H ⟶ C.variety) [IsMonHom p]
  (ker : ∀ U (f : U ⟶ H), f ≫ p = 1 → ∃ b, b ≫ i = f)


include ker in
theorem entry75JinLiftUnique (s φ : C.variety ⟶ H) [IsMonHom φ]
    (same : s ≫ p = φ ≫ p) (x : fieldSource L ⟶ C.variety) :
    x ≫ φ = (x ≫ s) / ((1 : fieldSource L ⟶ C.variety) ≫ s) := by
  let t : C.variety ⟶ fieldSource L := Over.homMk C.variety.hom (Category.comp_id _)
  let z := (1 : fieldSource L ⟶ C.variety) ≫ s
  let r := s / (t ≫ z)
  have ev (a : fieldSource L ⟶ C.variety) : a ≫ r = (a ≫ s) / z := by
    have ht : a ≫ t = 𝟙 _ := Over.OverMorphism.ext (Over.w a)
    unfold r
    rw [GrpObj.comp_div,← Category.assoc,ht,Category.id_comp]
  have hpost : r ≫ p = φ ≫ p := by
    unfold r z
    rw [GrpObj.div_comp,Category.assoc t,Category.assoc,same,MonObj.one_comp,
      MonObj.comp_one,div_one]
  obtain ⟨b,hb⟩ := ker _ (r / φ) (by rw [GrpObj.div_comp,hpost,div_eq_mul_inv,mul_inv_cancel])
  have h1 : (1 : fieldSource L ⟶ C.variety) ≫ b = 1 := by
    apply (cancel_mono i).mp
    rw [Category.assoc,hb,GrpObj.comp_div,ev,MonObj.one_comp φ,MonObj.one_comp i]
    unfold z
    rw [div_one,div_eq_mul_inv,mul_inv_cancel]
  have h := curve_affine_rigid C T b h1
  rw [h,MonObj.one_comp] at hb
  exact (congrArg (fun f : C.variety ⟶ H => x ≫ f) (div_eq_one.mp hb.symm).symm).trans (ev x)

include ker in
theorem entry75JinPhiKernel {A B M : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup M] [Module L M]
    (N : ℕ) (π : B →+ A) (κ : π.ker ≃+ Additive Lˣ)
    (a : A ≃+ schemePoints C.variety (fieldSource L))
    (b : schemePoints H (fieldSource L) ≃+ B)
    (proj : ∀ y, (a (π (b y))).toMul = y.toMul ≫ p)
    (n : C.variety ⟶ C.variety) [IsMonHom n]
    (hn : ∀ x, (a x).toMul ≫ n = (a (N • x)).toMul)
    (φ : C.variety ⟶ H) [IsMonHom φ] (hφ : φ ≫ p = n)
    (u : A →+ B) (hu : ∀ x, u x = b (Additive.ofMul ((a x).toMul ≫ φ)))
    (E : Over C.variety.left) (zero : C.variety.left ⟶ E.left)
    (j : Over.mk p.left ⟶ E) [IsOpenImmersion j.left]
    (complement : Set.range j.left = (Set.range zero)ᶜ)
    (hz : zero ≫ E.hom = 𝟙 C.variety.left)
    (e : 𝔸(Unit; C.variety.left) ⟶ E.left)
    (sq : IsPullback (𝔸(Unit; C.variety.left) ↘ C.variety.left) e n.left E.hom)
    (hzero : homOfVector (𝟙 C.variety.left) (fun _ : Unit => 0) ≫ e = n.left ≫ zero)
    (v : M) (raw : M → (Spec (.of L) ⟶ E.left))
    (axis : ∀ l : Lˣ, (b.symm (κ.symm (Additive.ofMul l)).val).toMul.left ≫ j.left =
      raw ((l : L) • v))
    (g : A → Lˣ) (coord : killedBy N A → M ≃ₗ[L] L)
    (value : ∀ x, coord x v = (g x.val : L))
    (fibre : ∀ (x : killedBy N A) (m : M), raw m =
      homOfVector (a x.val).toMul.left
        (fun _ : Unit => (Scheme.ΓSpecIso (.of L)).inv (coord x m)) ≫ e) :
    ∃ h : ∀ x, π (u x) = N • x, ∀ x : killedBy N A,
      (entry75JinKernelChar N π (entry75JinSplit N π κ u h) x).val.toMul = g x.val / g 0 := by
  let t := homOfVector (𝟙 C.variety.left) (fun _ : Unit => 1) ≫ e
  have spec := entry75JinTrivialization n.left E zero hz e sq hzero
  have read (x : killedBy N A) : (a x.val).toMul.left ≫ t = raw ((coord x).symm 1) := by
    unfold t
    rw [spec.2.2 _ (a x.val).toMul.left,fibre x]
    simp
  have divisor (x : killedBy N A) : (g x.val : L) • (coord x).symm 1 = v := by
    apply (coord x).injective
    rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one,value]
  obtain ⟨s,hs,hj⟩ := entry75JinTorsorSection C p n E zero j complement t spec.1 spec.2.1
  letI : IsMonHom (s ≫ p) := hs.symm ▸ (inferInstance : IsMonHom n)
  have base (x : A) : π (b (Additive.ofMul ((a x).toMul ≫ s))) = N • x := by
    apply a.injective
    apply Additive.toMul.injective
    rw [proj]
    change ((a x).toMul ≫ s) ≫ p = _
    rw [Category.assoc,hs,hn]

  have norm (x : A) : u x = b (Additive.ofMul ((a x).toMul ≫ s)) -
      b (Additive.ofMul ((a 0).toMul ≫ s)) := by
    rw [hu,← map_sub,map_zero a]
    apply congrArg b
    exact Additive.toMul.injective (entry75JinLiftUnique C i p ker s φ (hs.trans hφ.symm) (a x).toMul)
  suffices hr : ∀ x : killedBy N A, (κ ⟨b (Additive.ofMul ((a x).toMul ≫ s)),by
      change π (b _) = 0
      rw [base]; exact x.property⟩).toMul = (g x.val)⁻¹ by
    obtain ⟨h,rigid⟩ := entry75JinReciprocal N π κ
      (fun x => b (Additive.ofMul ((a x).toMul ≫ s))) base g hr u norm
    exact ⟨h,entry75JinSplit_pair N π κ u h g rigid⟩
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

#print axioms entry75JinPhiKernel
end
end Q484.JointCrystal
