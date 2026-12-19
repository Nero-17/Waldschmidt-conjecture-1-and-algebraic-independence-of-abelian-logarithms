import Q484.CrystalFull.Descend72NormSixN7
import Q484.CrystalFull.Descend72NormScaleN7

namespace Q484.CrystalFull
open IsLocalRing

theorem descend72NormEquationN7 {R K P : Type*} [CommRing R] [IsLocalRing R] [Field K]
    (i : R →+* K) (inj : Function.Injective i) (X Y : P → R)
    (ind : LinearIndependent (ResidueField R)
      (descend72NormFunctionsN7 (residue R ∘ X) (residue R ∘ Y)))
    (c : Fin 6 → K)
    (eq : ∀ p, i (Y p) ^ 2 =
      ∑ j, c j * descend72NormRowN7 (i (X p)) (i (Y p)) j) :
    ∃ a : Fin 6 → R, i ∘ a = c ∧
      (∀ p, (descend72NormCurveN7 a).toAffine.Equation (a 5 * X p) (a 5 * Y p)) ∧
      (∀ p, (descend72NormCurveN7 (residue R ∘ a)).toAffine.Equation
        (residue R (a 5) * residue R (X p)) (residue R (a 5) * residue R (Y p))) ∧
      ∀ x y : R, i y ^ 2 = ∑ j, c j * descend72NormRowN7 (i x) (i y) j →
        (descend72NormCurveN7 a).toAffine.Equation (a 5 * x) (a 5 * y) ∧
        (descend72NormCurveN7 (residue R ∘ a)).toAffine.Equation
          (residue R (a 5) * residue R x) (residue R (a 5) * residue R y) := by
  obtain ⟨_, a, _, _, ha, integral, reduced⟩ :=
    descend72NormSixN7 i inj X Y (fun p => Y p ^ 2) ind c (by
      intro p
      rw [map_pow, eq p]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _)
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · intro p
    apply descend72NormScaleN7
    exact (integral p).symm.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  · intro p
    apply descend72NormScaleN7 (residue R ∘ a) (residue R (X p)) (residue R (Y p))
    have h := reduced p
    rw [map_pow] at h
    exact h.symm.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  · intro x y h
    have he : y ^ 2 = ∑ j, a j * descend72NormRowN7 x y j := by
      apply inj
      rw [map_pow, map_sum, h]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : i (a j) = c j := congrFun ha j
      rw [map_mul, hj]
      fin_cases j <;> simp [descend72NormRowN7]
    refine ⟨descend72NormScaleN7 a x y he, ?_⟩
    apply descend72NormScaleN7 (residue R ∘ a) (residue R x) (residue R y)
    rw [← map_pow, he, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    fin_cases j <;> simp [descend72NormRowN7]

#print axioms descend72NormEquationN7
end Q484.CrystalFull
