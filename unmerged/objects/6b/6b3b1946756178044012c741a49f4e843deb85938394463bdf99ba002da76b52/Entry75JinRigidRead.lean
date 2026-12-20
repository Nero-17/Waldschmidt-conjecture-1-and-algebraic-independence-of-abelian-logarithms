import Q484.JointCrystal.Entry75JinSplitting
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {L : Type} [Field L] (C : AbelianVariety L)
  {T H : Over (Spec (.of L))} [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
  [GrpObj H] [IsCommMonObj H]
  (i : T ⟶ H) [Mono i] [IsMonHom i] (p : H ⟶ C.variety) [IsMonHom p]
  (ker : ∀ U (f : U ⟶ H), f ≫ p = 1 → ∃ b, b ≫ i = f)

open Q484.Height
include ker in
theorem entry75JinRigidRead {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (N : ℕ) (π : B →+ A) (κ : π.ker ≃+ Additive Lˣ)
    (a : A ≃+ schemePoints C.variety (fieldSource L))
    (b : schemePoints H (fieldSource L) ≃+ B)
    (s : C.variety ⟶ H) [IsMonHom (s ≫ p)]
    (g : A → Lˣ)
    (hs : ∀ x, π (b (Additive.ofMul ((a x).toMul ≫ s))) = N • x)
    (recip : ∀ x : killedBy N A, (κ ⟨b (Additive.ofMul ((a x.val).toMul ≫ s)),by
      change π (b _) = 0
      rw [hs]; exact x.property⟩).toMul = (g x.val)⁻¹) :
    ∃ (u : A →+ B) (h : ∀ x, π (u x) = N • x), ∀ x : killedBy N A,
      (κ ⟨u x.val,by change π (u x.val) = 0; rw [h]; exact x.property⟩).toMul =
        g 0 / g x.val := by
  obtain ⟨u,hu⟩ := entry75JinNormalizeSection C i p ker s
  refine ⟨b.toAddMonoidHom.comp (u.comp a.toAddMonoidHom),
    entry75JinReciprocal N π κ (fun x => b (Additive.ofMul ((a x).toMul ≫ s))) hs g recip _ ?_⟩
  intro x
  change b (u (a x)) = _
  rw [← map_sub, map_zero a]
  apply congrArg b
  exact Additive.toMul.injective (hu (a x))

#print axioms entry75JinRigidRead
end
end Q484.JointCrystal
