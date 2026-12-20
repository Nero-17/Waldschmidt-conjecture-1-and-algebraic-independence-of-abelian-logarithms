import Q484.JointCrystal.Entry75Variables

namespace Q484.JointCrystal
open Q484.Crystal MvPolynomial
variable {F K ι : Type*} [Field F] [Field K] [Algebra F K]
set_option maxHeartbeats 1600000

def entry75PlainStatement (F : Type*) [Field F] [Algebra F K]
    (M : Matrix (Fin 2) (Fin 2) K) (t d : F) : Prop :=
  RingHom.ker (aeval (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2)
      : MvPolynomial (Fin 2 × Fin 2) F →ₐ[F] K).toRingHom =
    Ideal.span {X (0,0) * X (1,1) - X (0,1) * X (1,0) - C d,
      X (0,0) + X (1,1) - C t}

theorem entry75Plain {M : Matrix (Fin 2) (Fin 2) K} {t d : F} {m : ι → K}
    (h : entry75SumStatement F M t d m) : entry75PlainStatement F M t d := by
  let i : MvPolynomial (Fin 2 × Fin 2) F →ₐ[F] MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F :=
    rename Sum.inl
  let r : MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F →ₐ[F] MvPolynomial (Fin 2 × Fin 2) F :=
    aeval (Sum.elim X (fun _ => 0))
  have ri : r.comp i = AlgHom.id _ _ := by ext <;> simp [r,i]
  let e : MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F →ₐ[F] K :=
    aeval (Sum.elim (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2) m)
  have ei : e.comp i = aeval (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2) := by
    ext <;> simp [e,i]
  unfold entry75PlainStatement
  unfold entry75SumStatement at h
  rw [← ei]
  ext p
  change i p ∈ RingHom.ker e.toRingHom ↔ _
  unfold e
  rw [h]
  constructor
  · intro hp
    have hr := Ideal.mem_map_of_mem r.toRingHom hp
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton] at hr
    have rp : r (i p) = p := DFunLike.congr_fun ri p
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rp] at hr
    simpa [r] using hr
  · intro hp
    have hi := Ideal.mem_map_of_mem i.toRingHom hp
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton] at hi
    simpa [i] using hi

theorem entry75PlainEmpty {M : Matrix (Fin 2) (Fin 2) K} {t d : F}
    (h : entry75SumStatement F M t d (fun i : Empty => nomatch i)) :
    entry75PlainStatement F M t d := entry75Plain h

private theorem emptyMarksIdeal {R : Type*} [CommRing R] (f : R →+* K) (a b : R)
    (h : RingHom.ker f = Ideal.span {a,b}) :
    marksIdeal f a b (fun i : Empty => nomatch i) := by
  let m : Empty → K := fun i => nomatch i
  have surj : Function.Surjective (C : R →+* MvPolynomial Empty R) := by
    let r := eval₂Hom (RingHom.id R) (fun i : Empty => nomatch i)
    have eq : C.comp r = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp [r]
      · intro i
        exact i.elim
    exact fun p => ⟨r p, DFunLike.congr_fun eq p⟩
  have hc : Ideal.comap C (RingHom.ker (eval₂Hom f m)) = RingHom.ker f := by
    ext x
    simp [RingHom.mem_ker]
  refine (Ideal.map_comap_of_surjective C surj (RingHom.ker (eval₂Hom f m))).symm.trans ?_
  rw [hc,h,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]

open Polynomial in
theorem entry75PlainFromTraceDet {M : Matrix (Fin 2) (Fin 2) K} {t d : F}
    (h : HasTraceDetIdeal (eval₂RingHom (chartEval F (M 0 0) (M 0 1)) (M 1 0)) (M 1 1)
      (Polynomial.C (Polynomial.C Polynomial.X)) (Polynomial.C Polynomial.X) Polynomial.X
      (Polynomial.C (Polynomial.C (Polynomial.C t))) (Polynomial.C (Polynomial.C (Polynomial.C d)))) :
    entry75PlainStatement F M t d := by
  letI : CommRing F[X] := inferInstance
  letI : CommRing F[X][X] := inferInstance
  letI : CommRing F[X][X][X] := inferInstance
  letI : CommRing F[X][X][X][X] := inferInstance
  apply entry75PlainEmpty
  apply entry75Sum
  unfold entry75IdealStatement
  exact emptyMarksIdeal (R := F[X][X][X][X]) _ _ _ h

#print axioms entry75Plain
#print axioms entry75PlainFromTraceDet
end Q484.JointCrystal

