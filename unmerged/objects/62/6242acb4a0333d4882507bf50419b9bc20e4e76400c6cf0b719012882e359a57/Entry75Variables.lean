import Q484.JointCrystal.Entry75Ideal

namespace Q484.JointCrystal
open Q484.Crystal Polynomial
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
variable {F K ι : Type*} [Field F] [Field K] [Algebra F K]

set_option backward.isDefEq.respectTransparency true
local instance instFour (F : Type*) [Field F] : CommRing F[X][X][X][X] :=
  letI : CommRing F[X] := inferInstance
  letI : CommRing F[X][X] := inferInstance
  letI : CommRing F[X][X][X] := inferInstance
  inferInstance

def entry75Flatten (F ι : Type*) [Field F] :
    MvPolynomial ι (Polynomial (Polynomial (Polynomial (Polynomial F)))) →+* MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F :=
  MvPolynomial.eval₂Hom
    (eval₂RingHom (eval₂RingHom (eval₂RingHom (eval₂RingHom MvPolynomial.C
      (MvPolynomial.X (.inl (0,0)))) (MvPolynomial.X (.inl (0,1))))
      (MvPolynomial.X (.inl (1,0)))) (MvPolynomial.X (.inl (1,1))))
    (fun j => MvPolynomial.X (.inr j))

def entry75Nest (F ι : Type*) [Field F] :
    MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F →+* MvPolynomial ι (Polynomial (Polynomial (Polynomial (Polynomial F)))) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (C.comp (C.comp (C.comp C))))
    (Sum.elim (fun ij => MvPolynomial.C
      (if ij.1 = 0 then (if ij.2 = 0 then C (C (C X)) else C (C X))
       else (if ij.2 = 0 then C X else X))) MvPolynomial.X)

def entry75Equiv (F ι : Type*) [Field F] :
    MvPolynomial ι (Polynomial (Polynomial (Polynomial (Polynomial F)))) ≃+* MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F where
  toFun := entry75Flatten F ι
  invFun := entry75Nest F ι
  map_add' := map_add _
  map_mul' := map_mul _
  left_inv := by
    have h : (entry75Nest F ι).comp (entry75Flatten F ι) = RingHom.id _ := by
      ext <;> simp [entry75Nest, entry75Flatten]
    exact fun x => DFunLike.congr_fun h x
  right_inv := by
    have h : (entry75Flatten F ι).comp (entry75Nest F ι) = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [entry75Nest, entry75Flatten]
      · rintro (⟨i,j⟩ | a)
        · fin_cases i <;> fin_cases j <;> simp [entry75Nest, entry75Flatten]
        · simp [entry75Nest, entry75Flatten]
    exact fun x => DFunLike.congr_fun h x

theorem entry75Eval (F : Type*) [Field F] [Algebra F K]
    (M : Matrix (Fin 2) (Fin 2) K) (m : ι → K) :
    (MvPolynomial.aeval (Sum.elim (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2) m)
      : MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F →ₐ[F] K).toRingHom.comp (entry75Flatten F ι) =
    MvPolynomial.eval₂Hom
      (eval₂RingHom (eval₂RingHom (chartEval F (M 0 0) (M 0 1)) (M 1 0)) (M 1 1)) m := by
  ext <;> simp [entry75Flatten, chartEval]

open MvPolynomial in
def entry75SumStatement (F : Type*) [Field F] [Algebra F K]
    (M : Matrix (Fin 2) (Fin 2) K) (t d : F) (m : ι → K) : Prop :=
  RingHom.ker (MvPolynomial.aeval (Sum.elim (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2) m)
      : MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F →ₐ[F] K).toRingHom =
    Ideal.span {MvPolynomial.X (.inl (0,0)) * MvPolynomial.X (.inl (1,1)) -
      MvPolynomial.X (.inl (0,1)) * MvPolynomial.X (.inl (1,0)) - MvPolynomial.C d,
      MvPolynomial.X (.inl (0,0)) + MvPolynomial.X (.inl (1,1)) - MvPolynomial.C t}

theorem entry75Sum {M : Matrix (Fin 2) (Fin 2) K} {t d : F} {m : ι → K}
    (h : entry75IdealStatement F M t d m) : entry75SumStatement F M t d m := by
  unfold entry75IdealStatement marksIdeal at h
  unfold entry75SumStatement
  rw [← entry75Eval] at h
  have hs : Function.Surjective (entry75Flatten F ι) := (entry75Equiv F ι).surjective
  refine (Ideal.map_comap_of_surjective (entry75Flatten F ι) hs (RingHom.ker
    (MvPolynomial.aeval (Sum.elim (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2) m)
      : MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F →ₐ[F] K).toRingHom)).symm.trans ?_
  refine (congrArg (Ideal.map (entry75Flatten F ι)) h).trans ?_
  rw [Ideal.map_span]
  simp [entry75Flatten]

#print axioms entry75Sum
end
end Q484.JointCrystal

