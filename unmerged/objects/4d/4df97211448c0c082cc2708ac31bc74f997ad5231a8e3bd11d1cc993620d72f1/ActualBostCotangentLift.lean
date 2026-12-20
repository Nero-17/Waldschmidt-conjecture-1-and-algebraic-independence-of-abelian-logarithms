import Q484.HeightFull.ActualBostCotangentCocycle
import Q484.HeightFull.ActualBostArrowLinearUnique
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [CharZero L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L] {A : AbelianVariety K}

theorem actualBostCotangentLift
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
        (∀ b : Fin F.degree → L, v E ∘ b = δ ∘ d →
          ∃ u : ActualArrowOver E F L, actualBostAll u b)) :
    ∀ E : VectorExtension A, E.degree = 1 → actualBostLineComparison E L := by
  refine actualBostCotangentAll dim v split ?_ actualBostArrowLinearRigid
  intro E hd F
  obtain ⟨T,s,x,y,r,t,z,d,δ,xy,rt,scale,charts,lift⟩ := cover E hd F
  refine ⟨δ ∘ d,fun b => ⟨lift b,?_⟩⟩
  rintro ⟨u,hu⟩
  obtain ⟨h,k,xr,yt,zero⟩ := charts u
  have e := actualBostCotangentCocycle s u hu x y r t z d h k xy rt xr yt
  funext i
  have hi := congrArg δ (congrFun e i)
  simp only [Pi.add_apply,map_add,scale] at hi
  have eq : δ (h i) = δ (k i) := sub_eq_zero.mp (by rw [← map_sub,zero])
  rw [eq,add_comm (δ (k i))] at hi
  exact (add_right_cancel hi).symm

#print axioms actualBostCotangentLift
end Q484.HeightFull
