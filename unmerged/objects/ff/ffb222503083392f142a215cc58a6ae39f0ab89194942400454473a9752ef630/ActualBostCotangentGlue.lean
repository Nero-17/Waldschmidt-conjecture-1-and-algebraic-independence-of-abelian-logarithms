import Q484.HeightFull.ActualBostCotangentLift
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem actualBostCotangentGlue
    {R H U V : Type*} [CommRing R] [AddCommGroup H]
    (l : U → R) (r : V → R) (δ : R →+ H)
    (exactness : ∀ q, δ q = 0 → ∃ h k, l h - r k = q)
    {Idx : Type*} (d c : Idx → R) (z : R)
    (eq : ∀ i, δ (z * c i) = δ (d i)) :
    ∃ (h : Idx → U) (k : Idx → V), ∀ a : R,
      d + ((l ∘ h) + fun i => a * c i) = (r ∘ k) + fun i => (z+a) * c i := by
  have lift (i : Idx) : ∃ h k, l h - r k = z * c i - d i :=
    exactness _ (by rw [map_sub, eq, sub_self])
  choose h k hk using lift
  refine ⟨h,k,fun a => ?_⟩
  funext i
  simp only [Pi.add_apply,Function.comp_apply,add_mul]
  have e := sub_eq_sub_iff_add_eq_add.mp (hk i)
  rw [← add_assoc, add_comm (d i), e, add_comm (z * c i), add_assoc]

#print axioms actualBostCotangentGlue
variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [CharZero L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L] {A : AbelianVariety K}

theorem actualBostCotangentCharts
    {H : Type*} [AddCommGroup H] [Module L H] [FiniteDimensional L H]
    (dim : Module.finrank L H = 1)
    (v : ∀ E : VectorExtension A, L →ₗ[L] H)
    (split : ∀ E : VectorExtension A, E.degree = 1 → v E 1 = 0 → actualBostSection E L)
    (cover : ∀ E : VectorExtension A, E.degree = 1 → ∀ F : VectorExtension A,
      ∃ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
        (x y : T ⟶ E.total) (r t : T ⟶ F.total)
        (z : Γ(T.left,⊤)) (d : Fin F.degree → Γ(T.left,⊤))
        (δ : Γ(T.left,⊤) →+ H),
        x = y * (E.kernel T (fun _ => z)).toMul ∧
        r = t * (F.kernel T d).toMul ∧
        (∀ a, δ (z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv a)) = v E a) ∧
        (∀ u : ActualArrowOver E F L, ∃ h k : Fin F.degree → Γ(T.left,⊤),
          u.app s x = r * (F.kernel T h).toMul ∧
          u.app s y = t * (F.kernel T k).toMul ∧ (∀ i, δ (h i - k i) = 0)) ∧
        (∃ (U V : Type) (l : U → Γ(T.left,⊤)) (m : V → Γ(T.left,⊤)),
          (∀ q, δ q = 0 → ∃ h k, l h - m k = q) ∧
          ∀ (b : Fin F.degree → L) (h : Fin F.degree → U) (k : Fin F.degree → V),
          (∀ a : Γ(T.left,⊤),
            d + ((l ∘ h) + fun i => a * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) =
              (m ∘ k) + fun i => (z+a) * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) →
          ∃ u : ActualArrowOver E F L, actualBostAll u b)) :
    ∀ E : VectorExtension A, E.degree = 1 → actualBostLineComparison E L := by

  apply actualBostCotangentLift dim v split
  intro E hd F
  obtain ⟨T,s,x,y,r,t,z,d,δ,xy,rt,scale,charts,U,V,l,m,exactness,glue⟩ := cover E hd F
  refine ⟨T,s,x,y,r,t,z,d,δ,xy,rt,scale,charts,fun b eq => ?_⟩
  obtain ⟨h,k,hk⟩ := actualBostCotangentGlue l m δ exactness d
    (fun i => s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) z
    (fun i => (scale (b i)).trans (congrFun eq i))
  exact glue b h k hk

#print axioms actualBostCotangentCharts
end Q484.HeightFull


