import Q484.HeightFull.ActualBostArrowLinearRep
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Polynomial Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero L]
  {A : AbelianVariety K} {E F : VectorExtension A}

theorem actualBostArrowLinearValue (u : ActualArrowOver E F L) :
    ∃ b : Fin F.degree → L, ∀ c : L,
      F.kernel (Over.mk (fieldSpecMap K L)) (fun i => (Scheme.ΓSpecIso (.of L)).inv (c * b i)) =
        Additive.ofMul (u.app (𝟙 _) (E.kernel (Over.mk (fieldSpecMap K L))
          (fun _ => (Scheme.ΓSpecIso (.of L)).inv c)).toMul) := by
  obtain ⟨p,hp⟩ := actualBostArrowLinearRep u
  let T := Over.mk (fieldSpecMap K L)
  let j := (Scheme.ΓSpecIso (.of L)).inv
  have hadd (a b : L) (i : Fin F.degree) :
      (p i).eval (a+b) = (p i).eval a + (p i).eval b := by
    have h : (fun k => j ((p k).eval (a+b))) =
        (fun k => j ((p k).eval a)) + (fun k => j ((p k).eval b)) := by
      apply F.faithful T
      rw [map_add, hp, hp, hp]
      have he : (fun _ : Fin E.degree => j (a+b)) =
          (fun _ => j a) + (fun _ => j b) := by funext k; simp [j]
      rw [he, map_add]
      exact congrArg Additive.ofMul (u.mul (𝟙 T) _ _)
    have hi := congrFun h i
    change j ((p i).eval (a+b)) = j ((p i).eval a) + j ((p i).eval b) at hi
    rw [← show j ((p i).eval a + (p i).eval b) = j ((p i).eval a) + j ((p i).eval b) by simp [j]] at hi
    exact (ConcreteCategory.bijective_of_isIso j).1 hi
  refine ⟨fun i => (p i).eval 1, fun c => ?_⟩
  have lin (i : Fin F.degree) : p i = X * C ((p i).eval 1) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := L)))
    rintro _ ⟨n,rfl⟩
    change (p i).eval (n : L) = _
    rw [eval_mul, eval_X, eval_C]
    induction n with
    | zero =>
      have h := hadd 0 0 i
      rw [zero_add] at h
      rw [Nat.cast_zero, zero_mul]
      exact add_left_cancel (show (p i).eval 0 + (p i).eval 0 = (p i).eval 0 + 0 by rw [← h,add_zero])
    | succ n ih => rw [Nat.cast_succ,hadd,ih,add_mul,one_mul]
  refine Eq.trans ?_ (hp c)
  apply congrArg (F.kernel T)
  funext i
  exact congrArg j (show c * (p i).eval 1 = (p i).eval c by
    simpa only [eval_mul,eval_X,eval_C] using (congrArg (eval c) (lin i)).symm)

#print axioms actualBostArrowLinearValue
end Q484.HeightFull

