import Q484.HeightFull.OrbitCoverCenterProduct
namespace Q484.Height

def centerRestrict {A B : Type} [AddCommGroup A] [AddCommGroup B] (N : ℕ)
    (f : A ≃+ B) : killedBy N A ≃+ killedBy N B where
  toFun := torsionProjection N f.toAddMonoidHom
  invFun := torsionProjection N f.symm.toAddMonoidHom
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv x := Subtype.ext (f.apply_symm_apply x.val)
  map_add' := map_add _

variable {I A B C T L : Type} [LinearOrder I] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup T] [Field L] [Algebra L ℂ] [IsAlgClosed L]
    {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
    (p : ∀ j, H j →+ B) (incMap : ∀ j, Additive Lˣ →+ H j)
    (e : T ≃+ fibreGroup p) (identify : B ≃+ A)
    {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
    (V : D.Coordinates ι u Λ η)
    (P q : I → A) (N : ℕ) (hn : 0 < N) (hq : ∀ i, N • q i = P i)
    (w : I → ℂ) (hw : ∀ i, ι (q i) = u (w i))
    (ψ : ∀ j : PairIndex I, H j ≃+ D.H (P j.val.2))
    (hp : ∀ j y, D.π (P j.val.2) (ψ j y) = identify (p j y))
    (hi : ∀ j m, ψ j (incMap j m) = D.j (P j.val.2) m)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (ζ : killedBy N (Additive Lˣ) ≃+ ZMod N)

include V hn hq hw hp hi e in
theorem center_line_basis :
    ∃ (line : ∀ j, ((ZMod N × ZMod N) × ZMod N) ≃+ killedBy N (H j))
      (basis : killedBy N T ≃+ TorsionCoords I N),
      (∀ j a m, p j (line j (a,m)).val = (β.symm a).val) ∧
      (∀ j m, (line j (0,m)).val = incMap j (ζ.symm m).val) ∧
      (∀ x i, (e (basis.symm x).val).val.1 i = (β.symm (x.1 i)).val) ∧
      (∀ x j, (e (basis.symm x).val).val.2 j = (line j (x.1 j.val.1,x.2 j)).val) ∧
      ∀ (x : TorsionCoords I N) (j : PairIndex I) v, ι (identify (β.symm (x.1 j.val.1)).val) = u (Λ v / N) →
        V.value (P j.val.2) (ψ j ((e (basis.symm x).val).val.2 j)) (Λ v / N)
          (N • w j.val.2) =
        Complex.exp (-(η v * w j.val.2)) * algebraMap L ℂ ((ζ.symm (x.2 j)).val.toMul : L) := by
  choose s hs hj hv using fun i =>
    PointBiextension.center_labels V N hn (q i) (P i) (hq i) (w i) (hw i)
  let b := β.symm.trans (centerRestrict N identify)
  let line (j : PairIndex I) := ((b.prodCongr ζ.symm).trans (s j.val.2)).trans
    (centerRestrict N (ψ j).symm)
  have he (j a m) : ψ j (line j (a,m)).val = (s j.val.2 (b a,ζ.symm m)).val :=
    (ψ j).apply_symm_apply _
  have proj (j a m) : p j (line j (a,m)).val = (β.symm a).val := by
    apply identify.injective
    rw [← hp,he,hs]
    rfl
  obtain ⟨basis,h₁,h₂⟩ := center_product_basis p e N β line proj
  refine ⟨line,basis,proj,?_,h₁,h₂,?_⟩
  · intro j m
    apply (ψ j).injective
    rw [he,map_zero,hj,hi]
  · intro x j v hx
    rw [h₂,he]
    exact hv j.val.2 _ _ v hx

end Q484.Height
