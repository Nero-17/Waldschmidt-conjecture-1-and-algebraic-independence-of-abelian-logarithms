import Q484.Crystal.TraceDet

namespace Q484.JointCrystal
open Q484.Crystal Polynomial
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1600000
variable {F K ι : Type*} [Field F] [Field K] [Algebra F K]

def marksIdeal {R : Type*} [CommRing R] (f : R →+* K) (a b : R) (m : ι → K) : Prop :=
  RingHom.ker (MvPolynomial.eval₂Hom f m) =
    Ideal.span {MvPolynomial.C a, MvPolynomial.C b}

def entry75IdealStatement (F : Type*) [Field F] [Algebra F K]
    (M : Matrix (Fin 2) (Fin 2) K) (t d : F) (m : ι → K) : Prop :=
  letI : CommRing F[X] := inferInstance
  letI : CommRing F[X][X] := inferInstance
  letI : CommRing F[X][X][X] := inferInstance
  letI : CommRing F[X][X][X][X] := inferInstance
  marksIdeal (R := F[X][X][X][X])
    (eval₂RingHom (eval₂RingHom (chartEval F (M 0 0) (M 0 1)) (M 1 0)) (M 1 1))
    (C (C (C X)) * X - C (C X) * C X - C (C (C (C d))))
    (C (C (C X)) + X - C (C (C (C t)))) m

private theorem markKernel {R : Type*} [CommRing R] (L : IntermediateField F K)
    (f : R →+* K) (hf : ∀ r, f r ∈ L) (m : ι → K) (hm : AlgebraicIndependent L m) :
    RingHom.ker (MvPolynomial.eval₂Hom f m) =
      Ideal.map MvPolynomial.C (RingHom.ker f) := by
  let g := f.codRestrict L hf
  have eg : (algebraMap L K).comp g = f := rfl
  have ek : RingHom.ker f = RingHom.ker g := by
    ext r
    simp only [RingHom.mem_ker]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [ek, ← MvPolynomial.ker_map]
  ext p
  rw [RingHom.mem_ker, RingHom.mem_ker]
  have eq : MvPolynomial.eval₂Hom f m p =
      MvPolynomial.aeval m (MvPolynomial.map g p) := by
    exact (MvPolynomial.eval₂Hom_map_hom g m (algebraMap L K) p).symm
  rw [eq, map_eq_zero_iff _ (algebraicIndependent_iff_injective_aeval.mp hm)]

private theorem evMem {R : Type*} [CommRing R] (L : IntermediateField F K)
    {f : R →+* K} {x : K} (hx : x ∈ L) (hf : ∀ r, f r ∈ L) :
    ∀ p, eval₂RingHom f x p ∈ L := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    change eval₂ f x (C a) * (eval₂ f x X)^i ∈ L
    rw [eval₂_C, eval₂_X]
    exact L.mul_mem (hf a) (L.pow_mem hx i)

private theorem extendIdeal {R : Type*} [CommRing R] (L : IntermediateField F K)
    (f : R →+* K) (a b : R) (h : RingHom.ker f = Ideal.span {a,b})
    (m : ι → K) (hm : AlgebraicIndependent L m) (hf : ∀ r, f r ∈ L) :
    marksIdeal f a b m := by
  unfold marksIdeal
  rw [markKernel L f hf m hm, h, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]

theorem entry75Ideal [Infinite F] {M : Matrix (Fin 2) (Fin 2) K} (gen : KatzOrbit F M)
    (t d : F) (ht : algebraMap F K t = M.trace) (hd : algebraMap F K d = M.det)
    (m : ι → K) (hm : AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range fun ij : Fin 2 × Fin 2 => M ij.1 ij.2)) m) :
    entry75IdealStatement F M t d m := by
  let L := IntermediateField.adjoin F (Set.range fun ij : Fin 2 × Fin 2 => M ij.1 ij.2)
  have mem (i j : Fin 2) : M i j ∈ L := IntermediateField.subset_adjoin F _ ⟨(i,j),rfl⟩
  have h := trace_det_ideal gen t d ht hd
  unfold HasTraceDetIdeal at h
  unfold entry75IdealStatement
  refine extendIdeal L _ _ _ h m hm ?_
  exact evMem L (mem 1 1) (evMem L (mem 1 0) (evMem L (mem 0 1)
    (evMem L (mem 0 0) fun x => L.algebraMap_mem x)))

#print axioms entry75Ideal
end Q484.JointCrystal
