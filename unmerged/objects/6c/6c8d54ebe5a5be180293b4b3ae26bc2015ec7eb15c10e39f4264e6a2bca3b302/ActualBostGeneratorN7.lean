import Q484.HeightFull.ActualBostCommonPushN7

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
  (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualBostGeneratorN7 (hd : E.degree = 1)
    (Hom : VectorExtension A → Type*)
    (q : ∀ F, Hom F) (unique : ∀ F (g : Hom F), g = q F)
    (value : ∀ F : VectorExtension A, Hom F → Fin F.degree → L)
    (eval : ∀ F : VectorExtension A, Hom F → (Over.mk (fieldSpecMap K L) ⟶ F.total))
    (gen : ∀ (F : VectorExtension A) (g : Hom F),
      F.kernel (Over.mk (fieldSpecMap K L))
        (fun j => (Scheme.ΓSpecIso (.of L)).inv (value F g j)) = Additive.ofMul (eval F g))
    (post : ∀ F : VectorExtension A, ActualArrowOver E F L → Hom F)
    (comp : ∀ (F : VectorExtension A) (f : ActualArrowOver E F L),
      eval F (post F f) = f.app (𝟙 _) (eval E (q E)))
    (pushout : ∀ (F : VectorExtension A) (g : Hom F) (a : Fin F.degree → L),
      (∀ j, a j * value E (q E) ⟨0,by omega⟩ = value F g j) →
      ∃ f : ActualArrowOver E F L, post F f = g ∧ actualBostAll f a) :
    actualBostLineComparison E L := by
  let i : Fin E.degree := ⟨0,by omega⟩
  let c := value E (q E) i
  have hc (j : Fin E.degree) : value E (q E) j = c :=
    congrArg (value E (q E)) (show j = i from Fin.ext (by omega))
  refine actualBostCommonPushN7 E L hd Hom q unique value c hc post ?_ pushout
  intro F f a ha j
  have he : (E.kernel (Over.mk (fieldSpecMap K L))
      (fun _ => (Scheme.ΓSpecIso (.of L)).inv c)).toMul = eval E (q E) := by
    have h := gen E (q E)
    have hv : (fun k => (Scheme.ΓSpecIso (.of L)).inv (value E (q E) k)) =
        (fun _ : Fin E.degree => (Scheme.ΓSpecIso (.of L)).inv c) := by
      funext k
      rw [hc k]
    rw [hv] at h
    exact congrArg Additive.toMul h
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have h := (actualBostAllIff f a).mp ha c
  rw [he,← comp F f] at h
  have hj := congrFun (F.faithful _ ((gen F (post F f)).trans h.symm)) j
  rw [mul_comm (a j) c]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L)).inv).1 hj

#print axioms actualBostGeneratorN7
end Q484.HeightFull
