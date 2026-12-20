import Q484.HeightFull.ActualBostCotangentAll
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [CharZero L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L] {A : AbelianVariety K}

theorem actualBostCotangentPush
    {H : Type*} [AddCommGroup H] [Module L H] [FiniteDimensional L H]
    (dim : Module.finrank L H = 1)
    (v : ∀ E : VectorExtension A, L →ₗ[L] H)
    (split : ∀ E : VectorExtension A, E.degree = 1 → v E 1 = 0 → actualBostSection E L)
    {D : VectorExtension A → Type*} [∀ F, Category (D F)]
    (target : ∀ F, D F)
    (push : ∀ E : VectorExtension A, E.degree = 1 → ∀ F : VectorExtension A,
      (Fin F.degree → L) → D F)
    (cls : ∀ F : VectorExtension A, D F → Fin F.degree → H)
    (bost : ∀ F (X Y : D F), cls F X = cls F Y ↔ Nonempty (X ≅ Y))
    (noAut : ∀ F (i : target F ≅ target F), i = Iso.refl _)
    (natural : ∀ E hd F b, cls F (push E hd F b) = v E ∘ b)
    (factor : ∀ E hd F b, {u : ActualArrowOver E F L // actualBostAll u b} ≃
      (push E hd F b ≅ target F)) :
    ∀ E : VectorExtension A, E.degree = 1 → actualBostLineComparison E L := by
  apply actualBostCotangentAll dim v split
  · intro E hd F
    refine ⟨cls F (target F), fun b => ?_⟩
    rw [← natural E hd F b, bost]
    constructor
    · rintro ⟨i⟩
      exact ⟨_, ((factor E hd F b).symm i).property⟩
    · rintro ⟨u,hu⟩
      exact ⟨factor E hd F b ⟨u,hu⟩⟩
  · intro E hd F u z b hu hz
    let i := factor E hd F b ⟨u,hu⟩
    let j := factor E hd F b ⟨z,hz⟩
    have h : i = j := by
      have e := congrArg Iso.hom (noAut F (i.symm ≪≫ j))
      change i.inv ≫ j.hom = 𝟙 _ at e
      apply Iso.ext
      exact (by simpa using congrArg (fun f => i.hom ≫ f) e.symm)
    exact congrArg Subtype.val ((factor E hd F b).injective h)

#print axioms actualBostCotangentPush
end Q484.HeightFull
