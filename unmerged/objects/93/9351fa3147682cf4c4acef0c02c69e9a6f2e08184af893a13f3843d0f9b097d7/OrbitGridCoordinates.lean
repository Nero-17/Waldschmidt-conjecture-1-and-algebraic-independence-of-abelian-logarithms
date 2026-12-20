import Q484.HeightFull.OrbitCoverColumnCoordinates
import Q484.HeightFull.OrbitGridUnit

namespace Q484.Height
open Q484.Crystal
variable {I E T Γ : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup T]
  [Group Γ] [DistribMulAction Γ E] (N : ℕ) [NeZero N] (P Q : E) (hQ : N • Q = P)
  (fixed : ∀ g : Γ, g • P = P)
  (basis : killedBy N E ≃+ TorsionCoords I N)
  (tower : E →+ T) (q : T) (basisL : killedBy N T ≃+ TorsionCoords I N)
  (eqQ : tower Q = q)
  (eqBasis : ∀ z, basis z = basisL (torsionProjection N tower z))


variable {A B C L : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Field L] [Algebra L ℂ] [IsAlgClosed L]
    {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
    (p : ∀ j, H j →+ B) (e : T ≃+ fibreGroup p) (identify : B ≃+ A)
    {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
    (V : D.Coordinates ι u Λ η)
    (b : I → A) (w : I → ℂ) (hb : ∀ i, ι (b i) = u (N • w i))
    (ψ : ∀ j : PairIndex I, H j ≃+ D.H (b j.val.2))
    (hp : ∀ j y, D.π (b j.val.2) (ψ j y) = identify (p j y))
    (hq : ∀ i, ι (identify ((e q).val.1 i)) = u (w i))
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (row : ∀ x i, (e (basisL.symm x).val).val.1 i = (β.symm (x.1 i)).val)
    (period : ∀ v : ℤ × ℤ, ι (identify (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) =
      u (Λ v / N))
    (center : ∀ (x : TorsionCoords I N) (j : PairIndex I) v,
      ι (identify (β.symm (x.1 j.val.1)).val) = u (Λ v / N) →
        V.value (b j.val.2) (ψ j ((e (basisL.symm x).val).val.2 j)) (Λ v / N)
          (N • w j.val.2) =
        Complex.exp (-(η v * w j.val.2)) *
          algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm (x.2 j)).val.toMul : L))

include eqQ eqBasis hb hp hq row period center in
theorem orbit_grid_coordinates {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
    (τ : Γ →* (PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N)))
    (g : Γ) (a : Fin d → ZMod N) :
    let x := (columnSplit I N (a ∘ idx.symm)).1
    let mat := orbitGridUnit idx (columnProduct (columnLinear N P Q hQ fixed basis) τ g)
    let y := (columnSplit I N ((mat.val.mulVec a) ∘ idx.symm)).1
    let R := tower (g • (x.1.val • Q + (basis.symm x.2).val))
    let v := fun i => (((y.2.1 i).1.val : ℤ), ((y.2.1 i).2.val : ℤ))
    let z := fun i => x.1.val • w i + Λ (v i) / N
    (∀ i, ι (identify ((e R).val.1 i)) = u (z i)) ∧
    ∀ j : PairIndex I,
      V.value (b j.val.2) (ψ j ((e R).val.2 j)) (z j.val.1) (N • w j.val.2) =
        V.value (b j.val.2) (ψ j ((e q).val.2 j)) (w j.val.1) (N • w j.val.2) ^ x.1.val *
          Complex.exp (-(η (v j.val.1) * w j.val.2) +
            ((y.2.2 j).val : ℂ) * (2 * Real.pi * Complex.I / N)) := by
  intro x mat y R v z
  have hy : y = columnLinear N P Q hQ fixed basis g x :=
    congrArg Prod.fst (orbitGridUnit_split idx (columnLinear N P Q hQ fixed basis) τ g a)
  have hv (i) : (columnLinear N P Q hQ fixed basis g x).2.1 i =
      (((v i).1 : ZMod N),((v i).2 : ZMod N)) := by
    rw [← hy]
    simp [v]
  have h := orbit_column_coordinates N P Q hQ fixed basis tower q basisL eqQ eqBasis
    p e identify V b w hb ψ hp hq β row period center g x v hv
  rw [hy]
  exact h

#print axioms orbit_grid_coordinates
end Q484.Height
