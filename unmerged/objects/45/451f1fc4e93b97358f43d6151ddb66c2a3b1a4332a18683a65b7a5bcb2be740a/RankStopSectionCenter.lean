import Q484.HeightFull.GridRootGlobal
import Q484.Height.MarkedKummer
namespace Q484.Height
open ComplexFactor MarkedProjection
variable {I U H A L C : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup H]
  [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup C]
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem rankStopSectionCenter {N : ℕ} [NeZero N]
    (D : I → PointBiextension A L) {ι : A →+ C} {u : I → ℂ →+ C}
    {Λ η : I → ℤ × ℤ →+ ℂ} (V : ∀ i, (D i).Coordinates ι (u i) (Λ i) (η i))
    (φ : H →+ A) (π : I → U →+ H) (mark : ∀ i : I, upperMarks i → H)
    (lift : ∀ i j, U →+ (D i).H (φ (mark i j)))
    (proj : ∀ i j x, (D i).π (φ (mark i j)) (lift i j x) = φ (π i x))
    (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (basis : killedBy N U ≃+ TorsionCoords I N)
    (row : ∀ x, (basis x).1 = 0 → ∀ i, π i x.val = 0)
    (col : ∀ x, (basis x).1 = 0 → ∀ i j, lift i j x.val =
      (D i).j (φ (mark i j)) (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val)
    (P Q : U) (hQ : N • Q = P) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (q : ∀ i, upperMarks i → ℂ)
    (hp : ∀ i j, ι (φ (mark i j)) = u i (q i j))
    (hq : ∀ i, ι (φ (π i Q)) = u i (z i / N))
    (base : ∀ i j, (V i).value (φ (mark i j)) (lift i j P) (z i) (q i j) =
      Complex.exp (centerExtend γ (.inl i) j - t i * q i j)) :
    ∃ b : PairIndex I → ZMod N, let Q' := Q + (basis.symm (0,b)).val
    N • Q' = P ∧ (∀ i, π i Q' = π i Q) ∧
    ∀ i j, (V i).value (φ (mark i j)) (lift i j Q') (z i / N) (q i j) =
      Complex.exp (centerExtend γ (.inl i) j / N - t i / N * q i j) := by
  have hr : IsPrimitiveRoot ((root 1).val.toMul : L) N := by
    apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap L ℂ) _ (algebraMap L ℂ).injective
    rw [hroot]
    exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have existsShift (i : I) (j : upperMarks i) :
      ∃ k : ZMod N, (V i).value (φ (mark i j))
        (lift i j Q + (D i).j (φ (mark i j)) (root k).val) (z i / N) (q i j) =
        Complex.exp (centerExtend γ (.inl i) j / N - t i / N * q i j) := by
    obtain ⟨y,hy,hπ,hv⟩ := PointBiextension.gridBaseMarkRoot (V i) N _ hr (φ (mark i j))
      (lift i j Q) (z i) (q i j) (centerExtend γ (.inl i) j) (t i) (hp i j)
      (by rw [proj,hq]) (by rw [← map_nsmul,hQ,base])
    obtain ⟨a,ha⟩ := ((D i).ker (φ (mark i j)) (y - lift i j Q)).mp (by rw [map_sub,hπ,sub_self])
    have hn : N • a = 0 := by
      apply (D i).inj (φ (mark i j))
      rw [map_nsmul,ha,nsmul_sub,hy,sub_self,map_zero]
    obtain ⟨k,hk⟩ := root.surjective ⟨a,hn⟩
    refine ⟨k, ?_⟩
    rw [hk]
    change (V i).value _ (lift i j Q + (D i).j _ a) _ _ = _
    rw [ha,add_sub_cancel]
    exact hv
  choose k hk using existsShift
  let b := fun l : PairIndex I => k l.val.1 ⟨l.val.2,l.property⟩
  let v := basis.symm (0,b)
  have hv : basis v = (0,b) := basis.apply_symm_apply _
  have hz : (basis v).1 = 0 := by rw [hv]
  refine ⟨b, ?_⟩
  intro Q'
  change N • (Q + v.val) = P ∧ _ ∧ _
  refine ⟨by rw [smul_add,hQ,v.property,add_zero], ?_, ?_⟩
  · intro i
    change π i (Q + v.val) = _
    rw [map_add,row v hz,add_zero]
  · intro i j
    change (V i).value _ (lift i j (Q + v.val)) _ _ = _
    rw [map_add,col v hz,hv]
    exact hk i j
#print axioms rankStopSectionCenter
end Q484.Height
