import Q484.SignedFull.CMTripleBasis22
import Q484.Signed.CMParameterPull22
namespace Q484.Signed
universe u
theorem cmPullTriple22 {I F : Type*} {ι : I → Type*} {K L : Type u}
    [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Nonempty (ι i)]
    (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (hx : AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1) (H z.1) z.2))
    (hk : Algebra.trdeg F K ≤ 1)
    {i j : I} {W : Submodule K (ι i → K)} {U : Submodule K (ι j → K)}
    {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (b : Module.Basis κ K W) (a : Module.Basis τ K U)
    {c d : K}
    {n l m N r s₀ : K} (hn : n ≠ 0) (hN : N ≠ 0)
    (q₁ : ι i → L) (q₂ : ι j → L) (H₁ : Sym2 (ι i) → L) (H₂ : Sym2 (ι j) → L)
    (hq₁ : ∀ x, q₁ x = algebraMap K L l * q i x)
    (hH₁ : ∀ x y, H₁ s(x,y) = algebraMap K L n * H i s(x,y) +
      algebraMap K L (l*m) * (q i x * q i y))
    (hq₂ : ∀ x, q₂ x = algebraMap K L r * q j x)
    (hH₂ : ∀ x y, H₂ s(x,y) = algebraMap K L N * H j s(x,y) +
      algebraMap K L (r*s₀) * (q j x * q j y))
    (hw : cmFormValue (cmColumns b) c q₁ H₁ = 0)
    (hu : cmFormValue (cmColumns a) d q₂ H₂ = 0) :
    (⟨i,W,cmParameterPull22 n l m c⟩ : Σ k, Submodule K (ι k → K) × K) =
      ⟨j,U,cmParameterPull22 N r s₀ d⟩ := by
  rw [cmFormValue_pull22 (cmColumns b) (l := l) (m := m) hn c (q i) q₁ (H i) H₁ hq₁ hH₁] at hw
  rw [cmFormValue_pull22 (cmColumns a) (l := r) (m := s₀) hN d (q j) q₂ (H j) H₂ hq₂ hH₂] at hu
  have nz (z : K) (hz : z ≠ 0) : algebraMap K L z ≠ 0 :=
    (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hz
  exact cmTripleBasis22 q H hx hk b a
    ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ (nz n hn)))
    ((mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ (nz N hN)))

#print axioms cmPullTriple22
end Q484.Signed
