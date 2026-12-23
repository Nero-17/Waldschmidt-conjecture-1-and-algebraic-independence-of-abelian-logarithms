import JMapHeightN17Torsion
namespace Q484.Height
theorem n17_addition {G K ι : Type*} [AddCommGroup G] [Field K]
    (H : G → ι → K) (c : G → G → ι → K)
    (zero : ∀ i, H 0 i = 1) (hn : ∀ x i, H x i ≠ 0)
    (sectionLaw : ∀ x y i, H (x + y) i = H x i * H y i * c x y i)
    (T : G) (N : ℕ) (hT : N • T = 0) (lift : ℕ → ι → K)
    (init : ∀ i, lift 0 i = 1)
    (step : ∀ n i, lift (n + 1) i = lift n i * lift 1 i * c (n • T) T i)
    (torsion : ∀ i, lift N i = 1) :
    ∃ ζ : ι → K, (∀ i, ζ i ^ N = 1) ∧
      (∀ i, ζ i = lift 1 i / H T i) ∧
      (∀ n i, lift n i = H (n • T) i * ζ i ^ n) ∧
      ∀ (v : G) (a : ι → K) i,
        lift 1 i * (a i * H v i) * c T v i = ζ i * a i * H (T + v) i := by
  obtain ⟨ζ,hζ,h1⟩ := (n17_lift_classification H c zero hn sectionLaw T N hT lift init step).mp torsion
  refine ⟨ζ,hζ,?_,?_,?_⟩
  · intro i
    exact (eq_div_iff (hn T i)).mpr ((mul_comm _ _).trans (h1 i).symm)
  · intro n i
    induction n with
    | zero => simp [init,zero]
    | succ n ih =>
      rw [step, ih, h1, succ_nsmul, sectionLaw, pow_succ]
      ring
  · intro v a i
    rw [h1,sectionLaw]
    ring
#print axioms n17_addition
end Q484.Height
