import Q484.HeightFull.GridRootAdjust
import Q484.HeightFull.GridRootTorsionLift
import Q484.HeightComplex.FactorModeTwist

namespace Q484.Height
open ComplexFactor MarkedProjection
variable {I U H A L C : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup H]
  [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup C]
  {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem gridRootGlobal (V : D.Coordinates ι u Λ η) (N : ℕ) [NeZero N]
    (r : Lˣ) (hr : IsPrimitiveRoot (r : L) N) (P : PairIndex I → A)
    (φ : H →+ A) (basePt : I → U →+ H) (liftT : ∀ j, U →+ D.H (P j))
    (proj : ∀ j x, D.π (P j) (liftT j x) = φ (basePt j.val.1 x))
    (sur : ∀ (a : I → H) (b : ∀ j, D.H (P j)), (∀ j, D.π (P j) (b j) = φ (a j.val.1)) →
      (∀ i, N • a i = 0) → (∀ j, N • b j = 0) →
      ∃ x, N • x = 0 ∧ (∀ i, basePt i x = a i) ∧ ∀ j, liftT j x = b j)
    (q p : U) (div : N • q = p) (z t : I → ℂ) (w γ : PairIndex I → ℂ)
    (hp : ∀ j, ι (P j) = u (w j))
    (hq : ∀ i, ι (φ (basePt i q)) = u (z i / N))
    (base : ∀ j, V.value (P j) (liftT j p) (z j.val.1) (w j) =
      Complex.exp (γ j - t j.val.1 * w j)) :
    ∃ q' : U, N • q' = p ∧ (∀ i, basePt i q' = basePt i q) ∧
      ∀ (i : I) (k : upperMarks i), let j : PairIndex I := ⟨(i,k.val),k.property⟩
      V.value (P j) (liftT j q') (z i / N) (w j) =
        Complex.exp (centerExtend γ (.inl i) k / N - t i / N * w j) := by
  choose y hy hπ hv using fun j => PointBiextension.gridBaseMarkRoot V N r hr (P j)
    (liftT j q) (z j.val.1) (w j) (γ j) (t j.val.1) (hp j)
    (by rw [proj,hq]) (by rw [← map_nsmul,div,base])
  obtain ⟨d,hd,hd₀,hd₁⟩ := sur (fun _ => 0) (fun j => y j - liftT j q)
    (fun j => by rw [map_sub,hπ,sub_self,map_zero]) (fun _ => smul_zero _)
    (fun j => by rw [smul_sub,hy,sub_self])
  refine ⟨q+d,by rw [smul_add,div,hd,add_zero],fun i => by rw [map_add,hd₀,add_zero],?_⟩
  intro i k j
  rw [map_add,hd₁,add_sub_cancel]
  exact hv j

#print axioms gridRootGlobal
end Q484.Height
