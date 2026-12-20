import Q484.HeightFull.ActualBostArrowLinearValue
import Q484.HeightFull.ActualBostCotangent
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [CharZero L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L] {A : AbelianVariety K}
  {E F : VectorExtension A}

def actualBostValue (u : ActualArrowOver E F L) (b : Fin F.degree → L) : Prop :=
  ∀ c : L,
    F.kernel (Over.mk (fieldSpecMap K L)) (fun i => (Scheme.ΓSpecIso (.of L)).inv (c * b i)) =
      Additive.ofMul (u.app (𝟙 _) (E.kernel (Over.mk (fieldSpecMap K L))
        (fun _ => (Scheme.ΓSpecIso (.of L)).inv c)).toMul)

theorem actualBostValueUnique (u : ActualArrowOver E F L) {b d : Fin F.degree → L}
    (hb : actualBostValue u b) (hd : actualBostValue u d) : b = d := by
  funext i
  have h := congrFun (F.faithful _ ((hb 1).trans (hd 1).symm)) i
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L)).inv).1
  simpa only [one_mul] using h

theorem actualBostCotangentValue
    {H : Type*} [AddCommGroup H] [Module L H] [FiniteDimensional L H]
    (dim : Module.finrank L H = 1)
    (v : VectorExtension A → H)
    (split : ∀ E : VectorExtension A, E.degree = 1 → v E = 0 → actualBostSection E L)
    (classes : ∀ E : VectorExtension A, E.degree = 1 → ∀ F : VectorExtension A,
      ∃ w : Fin F.degree → H, ∀ b : Fin F.degree → L, (∀ i, b i • v E = w i) ↔
        ∃ u : ActualArrowOver E F L, actualBostValue u b)
    (rigid : ∀ E : VectorExtension A, E.degree = 1 → ∀ (F : VectorExtension A)
      (u z : ActualArrowOver E F L) b, actualBostValue u b → actualBostValue z b → u = z) :
    ∀ E : VectorExtension A, E.degree = 1 → actualBostLineComparison E L := by
  intro E hd
  apply actualBostCotangent E L hd dim (v E) (split E hd)
  intro F
  obtain ⟨w,lift⟩ := classes E hd F
  have existsB (u : ActualArrowOver E F L) : ∃ b, actualBostValue u b :=
    actualBostArrowLinearValue u
  choose b hb using existsB
  have tot (u : ActualArrowOver E F L) : ∀ i, b u i • v E = w i := by
    exact (lift _).mpr ⟨u,hb u⟩
  let f : ActualArrowOver E F L → {a : Fin F.degree → L // ∀ i, a i • v E = w i} :=
    fun u => ⟨b u, tot u⟩
  refine ⟨w, ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩⟩
  · intro u z h
    have he : b u = b z := congrArg Subtype.val h
    exact rigid E hd F u z (b z) (he ▸ hb u) (hb z)
  · rintro ⟨a,ha⟩
    obtain ⟨u,hu⟩ := (lift a).mp ha
    exact ⟨u,Subtype.ext (actualBostValueUnique u (hb u) hu)⟩

#print axioms actualBostCotangentValue
end Q484.HeightFull
