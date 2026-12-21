import Q484.Signed.CMTriple
import Q484.Signed.CMFiniteBlocks

namespace Q484.Signed
universe u

variable {ι : Type*} (K : Type u) [Field K] [Algebra ℚ K]

noncomputable def cmRationalExtension (W : Submodule ℚ (ι → ℚ)) :
    Submodule K (ι → K) :=
  Submodule.span K ((fun x : ι → ℚ => fun j => algebraMap ℚ K (x j)) '' (W : Set (ι → ℚ)))

theorem cmRationalExtension_mem (W : Submodule ℚ (ι → ℚ)) (x : ι → ℚ) :
    (fun j => algebraMap ℚ K (x j)) ∈ cmRationalExtension K W ↔ x ∈ W := by
  refine ⟨?_, fun hx => Submodule.subset_span ⟨x,hx,rfl⟩⟩
  intro hx
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  have mul (a : K) (r : ℚ) : f (a * algebraMap ℚ K r) = f a * r := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have aux (y : ι → K) (hy : y ∈ cmRationalExtension K W) :
      ∀ a : K, (fun j => f (a * y j)) ∈ W := by
    unfold cmRationalExtension at hy
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨z,hz,rfl⟩ := h
      intro a
      simp only [mul]
      exact W.smul_mem (f a) hz
    | zero =>
      intro a
      simp only [Pi.zero_apply, mul_zero, map_zero]
      exact W.zero_mem
    | add y z _ _ iy iz =>
      intro a
      simpa only [Pi.add_apply, mul_add, map_add, Pi.add_def] using W.add_mem (iy a) (iz a)
    | smul b y _ iy =>
      intro a
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using iy (a*b)
  have h := aux _ hx 1
  simp only [mul, hf] at h
  simpa only [one_mul] using h

theorem cmRationalExtension_injective :
    Function.Injective (cmRationalExtension (ι := ι) K) := by
  intro W U h
  ext x
  rw [← cmRationalExtension_mem K W x, ← cmRationalExtension_mem K U x, h]

theorem cm_rational_signed_unique {I F : Type*} {η : I → Type*} {L : Type u}
    [Field F] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] [∀ i, Fintype (η i)] [∀ i, DecidableEq (η i)]
    [∀ i, Nonempty (η i)]
    (q : ∀ i, η i → L) (H : ∀ i, Sym2 (η i) → L)
    (marks : ∀ s : Finset I, AlgebraicIndependent F
      (fun z : Σ i : ↥s, η i.val ⊕ Sym2 (η i.val) =>
        Sum.elim (q z.1.val) (H z.1.val) z.2))
    (hk : Algebra.trdeg F K ≤ 1) (slope : I → Bool → K)
    (sep : ∀ i, Function.Injective (slope i))
    {i j : I} {W : Submodule ℚ (η i → ℚ)} {U : Submodule ℚ (η j → ℚ)}
    [Nonempty (Fin (Module.finrank K (cmRationalExtension K W)))]
    [Nonempty (Fin (Module.finrank K (cmRationalExtension K U)))]
    {a b : Bool}
    (hw : cmFormValue (cmColumns (Module.finBasis K (cmRationalExtension K W)))
      (slope i a) (q i) (H i) = 0)
    (hu : cmFormValue (cmColumns (Module.finBasis K (cmRationalExtension K U)))
      (slope j b) (q j) (H j) = 0) :
    (⟨i,W,a⟩ : Σ k, Submodule ℚ (η k → ℚ) × Bool) = ⟨j,U,b⟩ := by
  have hx := cm_finite_blocks (fun z : Σ k, η k ⊕ Sym2 (η k) =>
      Sum.elim (q z.1) (H z.1) z.2) marks
  have e := cm_triple_unique q H hx hk hw hu
  have hij : i = j := congrArg Sigma.fst e
  subst j
  have pair : (cmRationalExtension K W, slope i a) =
      (cmRationalExtension K U, slope i b) := by simpa using e
  have hW := cmRationalExtension_injective K (congrArg Prod.fst pair)
  have ha := sep i (congrArg Prod.snd pair)
  subst U
  subst b
  rfl

end Q484.Signed


#print axioms Q484.Signed.cmRationalExtension_mem

#print axioms Q484.Signed.cmRationalExtension_injective

#print axioms Q484.Signed.cm_rational_signed_unique
