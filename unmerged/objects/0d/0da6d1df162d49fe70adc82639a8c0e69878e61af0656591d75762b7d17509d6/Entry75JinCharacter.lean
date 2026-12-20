import Q484.JointCrystal.Entry75JinTrivialization
open CategoryTheory AlgebraicGeometry
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height AffineSpace
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

def entry75JinKernelChar {A B L : Type} [AddCommGroup A] [AddCommGroup B] [Field L]
    (N : ℕ) (π : B →+ A) (ψ : nPullback N π ≃+ (A × Additive Lˣ)) :
    killedBy N A →+ killedBy N (Additive Lˣ) :=
  (torsionProjection N ((AddMonoidHom.snd A (Additive Lˣ)).comp ψ.toAddMonoidHom)).comp
    (pullbackSection N π)

theorem entry75JinKernelEq {A L : Type} [AddCommGroup A] [Field L]
    (N : ℕ) (g : A → Lˣ) (χ : killedBy N A →+ killedBy N (Additive Lˣ))
    (ratio : ∀ x, (χ x).val.toMul = g x.val / g 0)
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
    (t : killedBy N A) (milne : ∀ x, (e x t).val.toMul = g 0 / g x.val) :
    ∀ x, χ x = (-e) x t := by
  intro x
  apply Subtype.ext
  apply Additive.toMul.injective
  change (χ x).val.toMul = (e x t).val.toMul⁻¹
  rw [ratio,milne,inv_div]

variable {L : Type} [Field L] (C : AbelianVariety L)
  {T H : Over (Spec (.of L))} [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
  [GrpObj H] [IsCommMonObj H]
  (i : T ⟶ H) [Mono i] [IsMonHom i] (p : H ⟶ C.variety) [IsMonHom p]
  (ker : ∀ U (f : U ⟶ H), f ≫ p = 1 → ∃ b, b ≫ i = f)

include ker in
theorem entry75JinCharacter {A B M : Type} [AddCommGroup A] [AddCommGroup B]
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
    ∃ (u : A →+ B) (h : ∀ x, π (u x) = N • x),
      (∀ x : killedBy N A, (κ ⟨u x.val,by
        change π (u x.val) = 0; rw [h]; exact x.property⟩).toMul = g 0 / g x.val) ∧
      let ψ := entry75JinSplit N π κ u h
      let χ := entry75JinKernelChar N π ψ
      (∀ x, (χ x).val.toMul = g x.val / g 0) ∧
      (∀ x, (g x.val / g 0)^N = 1 ∧ (χ x = 0 ↔ g x.val = g 0)) ∧
      (∀ (x : killedBy N A) (z : nPullback N π),
        (ψ (z + (pullbackSection N π x).val)).2.toMul = (ψ z).2.toMul * (g x.val / g 0)) ∧
      ∀ (w : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
        (t : killedBy N A), (∀ x, (w x t).val.toMul = g 0 / g x.val) →
        ∀ x, (ψ (pullbackSection N π x).val).2 = ((-w) x t).val := by
  obtain ⟨u,h,rigid⟩ := entry75JinTrivialRead C i p ker N π κ a b proj n hn E zero j
    complement hz e sq hzero v raw axis g coord value fibre
  refine ⟨u,h,rigid,?_⟩
  intro ψ χ
  have ratio (x : killedBy N A) : (χ x).val.toMul = g x.val / g 0 :=
    entry75JinSplit_pair N π κ u h g rigid x
  refine ⟨ratio,?_,?_,?_⟩
  · intro x
    constructor
    · rw [← ratio]
      exact (χ x).property
    · rw [← div_eq_one (a := g x.val) (b := g 0),← ratio]
      exact ⟨fun hx => by rw [hx]; rfl,fun hx => Subtype.ext (Additive.toMul.injective hx)⟩
  · intro x z
    rw [map_add,Prod.snd_add,← ratio]
    rfl
  · intro w t milne x
    exact congrArg Subtype.val (entry75JinKernelEq N g χ ratio w t milne x)

#print axioms entry75JinCharacter
end
end Q484.JointCrystal
