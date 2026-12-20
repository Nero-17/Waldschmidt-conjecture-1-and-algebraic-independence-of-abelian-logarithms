import Q484.HeightFull.ActualBostArrowLinear
import Q484.HeightFull.ActualBostCotangent

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Polynomial Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [CharZero L]
  {A : AbelianVariety K} {E F : VectorExtension A}

theorem actualBostCotangentArrow
    {H : Type*} [AddCommGroup H] [Module L H] (v : H) (w : Fin F.degree → H)
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : L → (T ⟶ E.total)) (hx : ∀ a b, x (a+b) = x a * x b)
    (coord : (T ⟶ F.total) → Fin F.degree → L)
    (add : ∀ (u : ActualArrowOver E F L) a b, coord (u.app s (x a) * u.app s (x b)) =
      coord (u.app s (x a)) + coord (u.app s (x b)))
    (rep : ∀ u : ActualArrowOver E F L, ∃ p : Fin F.degree → L[X],
      ∀ a i, (p i).eval a = coord (u.app s (x a)) i)
    (rigid : ∀ u z : ActualArrowOver E F L,
      (∀ a, coord (u.app s (x a)) = coord (z.app s (x a))) → u = z)
    (bost : ∀ b : Fin F.degree → L, (∀ i, b i • v = w i) ↔
      ∃ u : ActualArrowOver E F L, ∀ a i, coord (u.app s (x a)) i = b i * a) :
    Nonempty (ActualArrowOver E F L ≃ {b : Fin F.degree → L // ∀ i, b i • v = w i}) := by
  have lin (u : ActualArrowOver E F L) (a : L) (i : Fin F.degree) :
      coord (u.app s (x a)) i = coord (u.app s (x 1)) i * a := by
    obtain ⟨p,hp⟩ := rep u
    rw [← hp a i, actualBostArrowLinear u s x hx p coord (add u) hp i, eval_mul, eval_C, eval_X]
  let f : ActualArrowOver E F L → {b : Fin F.degree → L // ∀ i, b i • v = w i} :=
    fun u => ⟨coord (u.app s (x 1)), (bost _).mpr ⟨u, lin u⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro u z h
    apply rigid
    intro a
    funext i
    rw [lin u a i, lin z a i]
    exact congrArg (fun b : Fin F.degree → L => b i * a) (congrArg Subtype.val h)
  · rintro ⟨b,hb⟩
    obtain ⟨u,hu⟩ := (bost b).mp hb
    refine ⟨u, Subtype.ext ?_⟩
    funext i
    exact (hu 1 i).trans (mul_one _)

#print axioms actualBostCotangentArrow
end Q484.HeightFull
