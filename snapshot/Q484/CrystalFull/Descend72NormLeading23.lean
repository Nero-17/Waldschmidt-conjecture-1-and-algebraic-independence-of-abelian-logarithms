import Q484.CrystalFull.Descend72NormEquationN7
import Q484.CrystalFull.Descend72NormLeadingN7

namespace Q484.CrystalFull
open IsLocalRing

theorem descend72NormLeading23 {R K P D F k : Type*}
    [CommRing R] [IsLocalRing R] [Field K] [CommRing D] [Field F] [Field k]
    (i : R →+* K) (inj : Function.Injective i) (X Y : P → R)
    (ind : LinearIndependent (ResidueField R)
      (descend72NormFunctionsN7 (residue R ∘ X) (residue R ∘ Y)))
    (c : Fin 6 → K)
    (eq : ∀ p, i (Y p) ^ 2 =
      ∑ j, c j * descend72NormRowN7 (i (X p)) (i (Y p)) j)
    (s : R →+* D) (e : D →+* k) [IsLocalHom (e.comp s)]
    (j : D →+* F) (hj : Function.Injective j) (u : K →+* F)
    (compat : ∀ r, j (s r) = u (i r))
    (t U V : D) (ht : e t = 0) (hv : e V ≠ 0) (ht' : j t ≠ 0)
    (generic : (j V / j t ^ 3) ^ 2 =
      ∑ m, u (c m) * descend72NormRowN7 (j U / j t ^ 2) (j V / j t ^ 3) m) :
    ∃ a : Fin 6 → R, i ∘ a = c ∧ IsUnit (a 5) ∧
      ∀ x y : R, i y ^ 2 = ∑ m, c m * descend72NormRowN7 (i x) (i y) m →
        (descend72NormCurveN7 a).toAffine.Equation (a 5 * x) (a 5 * y) ∧
        (descend72NormCurveN7 (residue R ∘ a)).toAffine.Equation
          (residue R (a 5) * residue R x) (residue R (a 5) * residue R y) := by
  obtain ⟨a, ha, _, _, all⟩ := descend72NormEquationN7 i inj X Y ind c eq
  refine ⟨a, ha, ?_, all⟩
  apply descend72NormLeadingN7 s e a t U V ht hv
  apply hj
  have hc (m : Fin 6) : j (s (a m)) = u (c m) :=
    (compat _).trans (congrArg u (show i (a m) = c m from congrFun ha m))
  simp only [map_pow, map_add, map_mul, hc]
  simp [Fin.sum_univ_succ, descend72NormRowN7] at generic
  field_simp [ht'] at generic
  linear_combination generic

#print axioms descend72NormLeading23
end Q484.CrystalFull
