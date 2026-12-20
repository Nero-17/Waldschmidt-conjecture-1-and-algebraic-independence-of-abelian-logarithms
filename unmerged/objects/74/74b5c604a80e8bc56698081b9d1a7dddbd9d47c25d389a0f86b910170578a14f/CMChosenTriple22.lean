import Q484.SignedFull.CMPullTriple22
namespace Q484.Signed
universe u
theorem cmChosenTriple22 {I F : Type*} {ι : I → Type*} {K L : Type u}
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

    (n l m : I → K) (hn : ∀ k, n k ≠ 0) (hl : ∀ k, l k ≠ 0)
    (q' : ∀ k, ι k → L) (H' : ∀ k, Sym2 (ι k) → L)
    (hq : ∀ k x, q' k x = algebraMap K L (l k) * q k x)
    (hH : ∀ k x y, H' k s(x,y) = algebraMap K L (n k) * H k s(x,y) +
      algebraMap K L (l k*m k) * (q k x * q k y))
    (hw : cmFormValue (cmColumns b) c (q' i) (H' i) = 0)
    (hu : cmFormValue (cmColumns a) d (q' j) (H' j) = 0) :
    (⟨i,W,c⟩ : Σ k, Submodule K (ι k → K) × K) = ⟨j,U,d⟩ := by
  have h := cmPullTriple22 q H hx hk b a (l := l i) (m := m i)
    (r := l j) (s₀ := m j) (hn i) (hn j)
    (q' i) (q' j) (H' i) (H' j) (hq i) (hH i) (hq j) (hH j) hw hu
  have hij : i = j := congrArg Sigma.fst h
  subst j
  have hp : (W, cmParameterPull22 (n i) (l i) (m i) c) =
      (U, cmParameterPull22 (n i) (l i) (m i) d) := by simpa using h
  have hWU : W = U := congrArg Prod.fst hp
  have hcd : c = d := cmParameterPull22_injective (hn i) (hl i) (m i)
    (congrArg Prod.snd hp)
  subst U
  subst d
  rfl

theorem cmParameterPull22_rescale {K : Type*} [Field K] {t n : K}
    (ht : t ≠ 0) (hn : n ≠ 0) (l m c : K) :
    cmParameterPull22 (t^2*n) (t*l) (t*m) c = cmParameterPull22 n l m c := by
  unfold cmParameterPull22
  field_simp
  <;> ring

#print axioms cmChosenTriple22
#print axioms cmParameterPull22_rescale
end Q484.Signed
