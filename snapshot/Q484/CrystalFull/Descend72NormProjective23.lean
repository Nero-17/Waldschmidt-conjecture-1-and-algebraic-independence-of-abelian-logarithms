import Q484.CrystalFull.Descend72NormDistinctN7
import Q484.CrystalFull.Descend72NormFrameN7

namespace Q484.CrystalFull

/-- The same change of frames scales all three homogeneous norms, even at zeros. -/
theorem descend72NormProjective23 {R B K n : Type*} [CommRing R] [CommRing B]
    [Field K] [Algebra R B] [Algebra R K] [Fintype n] [DecidableEq n]
    (b : Module.Basis n R B) (φ : n → B →ₐ[R] K) (inj : Function.Injective φ)
    (x : Fin 3 → B) (u : n → K) (v : Fin 3 → n → K)
    (hv : ∀ a i, φ i (x a) = u i * v a i)
    (L P : (Matrix n n R)ˣ) :
    let M : Fin 3 → Matrix n n R := fun a => LinearMap.toMatrix b b (Algebra.lmul R B (x a))
    ∃ d : Rˣ, ∀ a,
      algebraMap R K ((L : Matrix n n R) * M a * (P : Matrix n n R)).det =
        algebraMap R K (d : R) * ((∏ i, u i) * ∏ i, v a i) := by
  intro M
  obtain ⟨h, _, _⟩ := descend72NormEvalSplitN7 b φ x (algebraMap R K)
    (descend72NormDistinctN7 b φ inj)
  obtain ⟨d, hd, _⟩ := descend72NormFrameN7 L P (M 0) (M 1) (M 2)
  refine ⟨d, fun a => ?_⟩
  have ha : ((L : Matrix n n R) * M a * (P : Matrix n n R)).det =
      (d : R) * (M a).det := by
    fin_cases a
    · exact hd 0
    · exact hd 1
    · exact hd 2
  rw [ha, map_mul, h a]
  simp only [hv, Finset.prod_mul_distrib]

#print axioms descend72NormProjective23
end Q484.CrystalFull
