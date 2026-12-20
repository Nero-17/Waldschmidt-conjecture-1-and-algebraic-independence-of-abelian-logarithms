import Q484.HeightFull.ActualBostCotangentArrow
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Polynomial Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [CharZero L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L] {A : AbelianVariety K}

theorem actualBostCotangentSupply
    {H : Type*} [AddCommGroup H] [Module L H] [FiniteDimensional L H]
    (dim : Module.finrank L H = 1)
    (v : VectorExtension A → H)
    (split : ∀ E : VectorExtension A, E.degree = 1 → v E = 0 → actualBostSection E L)
    (data' : ∀ E : VectorExtension A, E.degree = 1 → ∀ F : VectorExtension A,
      ∃ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
        (x : L → (T ⟶ E.total)) (coord : (T ⟶ F.total) → Fin F.degree → L)
        (w : Fin F.degree → H) (push : (Fin F.degree → L) → Fin F.degree → H),
        (∀ a b, x (a+b) = x a * x b) ∧
        (∀ (u : ActualArrowOver E F L) a b, coord (u.app s (x a) * u.app s (x b)) =
          coord (u.app s (x a)) + coord (u.app s (x b))) ∧
        (∀ u : ActualArrowOver E F L, ∃ p : Fin F.degree → L[X],
          ∀ a i, (p i).eval a = coord (u.app s (x a)) i) ∧
        (∀ u z : ActualArrowOver E F L,
          (∀ a, coord (u.app s (x a)) = coord (z.app s (x a))) → u = z) ∧
        (∀ b i, push b i = b i • v E) ∧
        (∀ b, push b = w ↔ ∃ u : ActualArrowOver E F L,
          ∀ a i, coord (u.app s (x a)) i = b i * a)) :
    ∀ E : VectorExtension A, E.degree = 1 → actualBostLineComparison E L := by
  intro E hd
  apply actualBostCotangent E L hd dim (v E) (split E hd)
  intro F
  obtain ⟨T,s,x,coord,w,push,hx,add,rep,rigid,formula,lift⟩ := data' E hd F
  refine ⟨w, actualBostCotangentArrow (v E) w s x hx coord add rep rigid ?_⟩
  intro b
  rw [← lift b, funext_iff]
  simp only [formula]

#print axioms actualBostCotangentSupply
end Q484.HeightFull
