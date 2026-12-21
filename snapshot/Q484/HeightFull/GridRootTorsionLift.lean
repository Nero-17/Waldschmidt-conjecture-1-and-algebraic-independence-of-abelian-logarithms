import Q484.HeightFull.GridRootSection
import Q484.HeightFull.OrbitCoverCenterProduct
namespace Q484.Height
variable {I U H A L : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup H]
  [AddCommGroup A] [Field L]
set_option maxHeartbeats 2400000

theorem gridRootTorsionLift (N : ℕ) (D : PointBiextension A L) (P : PairIndex I → A)
    (φ : H →+ A) (basePt : I → U →+ H) (liftT : ∀ j, U →+ D.H (P j))
    (ker : ∀ x, (∀ i, basePt i x = 0) → (∀ j, liftT j x = 0) →
      ∃! y, (∀ i, basePt i y = 0) ∧ (∀ j, liftT j y = 0) ∧ N • y = x)
    (sur : ∀ (a : I → H) (b : ∀ j, D.H (P j)), (∀ j, D.π (P j) (b j) = φ (a j.val.1)) →
      ∃ x, (∀ i, basePt i x = a i) ∧ ∀ j, liftT j x = b j)
    :
    (∀ x y, N • x = 0 → N • y = 0 → (∀ i, basePt i x = basePt i y) →
      (∀ j, liftT j x = liftT j y) → x = y) ∧
    (∀ (a : I → H) (b : ∀ j, D.H (P j)), (∀ j, D.π (P j) (b j) = φ (a j.val.1)) →
      (∀ i, N • a i = 0) → (∀ j, N • b j = 0) →
      ∃ x, N • x = 0 ∧ (∀ i, basePt i x = a i) ∧ ∀ j, liftT j x = b j) := by
  constructor
  · intro x y hx hy h g
    have hz := ker 0 (fun i => map_zero _) (fun j => map_zero _)
    apply sub_eq_zero.mp
    exact hz.unique
      ⟨fun i => by rw [map_sub,h,sub_self],fun j => by rw [map_sub,g,sub_self],
        by rw [smul_sub,hx,hy,sub_self]⟩
      ⟨fun i => map_zero _,fun j => map_zero _,smul_zero _⟩
  · intro a b hp ha hb
    obtain ⟨u,hu,gu⟩ := sur a b hp
    obtain ⟨v,⟨hv,gv,hN⟩,_⟩ := ker (N • u)
      (fun i => by rw [map_nsmul,hu,ha]) (fun j => by rw [map_nsmul,gu,hb])
    exact ⟨u-v,by rw [smul_sub,hN,sub_self],fun i => by rw [map_sub,hu,hv,sub_zero],
      fun j => by rw [map_sub,gu,gv,sub_zero]⟩
#print axioms gridRootTorsionLift
end Q484.Height
