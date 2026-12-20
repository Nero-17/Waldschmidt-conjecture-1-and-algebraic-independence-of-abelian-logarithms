import Q484.HeightFull.GridOrbitLifted
import Q484.HeightFull.GridPeriodLog
namespace Q484.Height
open Q484.Crystal ComplexFactor MarkedProjection Q484.Mixed Q484.FourierCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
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
    (b : I → A) (Z : I → ℂ) (hb : ∀ i, ι (b i) = u (N • (Z i / N)))
    (ψ : ∀ j : PairIndex I, H j ≃+ D.H (b j.val.2))
    (hp : ∀ j y, D.π (b j.val.2) (ψ j y) = identify (p j y))
    (hq : ∀ i, ι (identify ((e q).val.1 i)) = u ((Z i / N)))
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (row : ∀ x i, (e (basisL.symm x).val).val.1 i = (β.symm (x.1 i)).val)
    (period : ∀ v : ℤ × ℤ, ι (identify (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) =
      u (Λ v / N))
    (center : ∀ (x : TorsionCoords I N) (j : PairIndex I) v,
      ι (identify (β.symm (x.1 j.val.1)).val) = u (Λ v / N) →
        V.value (b j.val.2) (ψ j ((e (basisL.symm x).val).val.2 j)) (Λ v / N)
          (N • (Z j.val.2 / N)) =
        Complex.exp (-(η v * (Z j.val.2 / N))) *
          algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm (x.2 j)).val.toMul : L))

include eqQ eqBasis hb hp hq row period center in
theorem gridOrbitMark {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
    (τ : Γ →* (PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N)))
    (g : Γ) (a : Fin d → ZMod N) :
    let x := (columnSplit I N (a ∘ idx.symm)).1
    let mat := orbitGridUnit idx (columnProduct (columnLinear N P Q hQ fixed basis) τ g)
    let y := (columnSplit I N ((mat.val.mulVec a) ∘ idx.symm)).1
    let R := tower (g • (x.1.val • Q + (basis.symm x.2).val))
    let v := fun i : I => gridPeriodLift idx.symm (mat.val.mulVec a) (.inl i)
    let z := fun i => ((y.1.val : ℂ) * Z i + Λ (v i)) / N
    (∀ i, u (z i) = ι (identify ((e R).val.1 i))) ∧
    ∀ i : I, ∀ j : upperMarks i,
      let l : PairIndex I := ⟨(i,j.val),j.property⟩
      V.value (b j.val) (ψ l ((e R).val.2 l)) (z i) (N • (Z j.val / N)) =
        V.value (b j.val) (ψ l ((e q).val.2 l)) (Z i / N) (N • (Z j.val / N)) ^ y.1.val *
          Complex.exp (-(η (v i) * (Z j.val / N)) +
            ((y.2.2 l).val : ℂ) * (2 * Real.pi * Complex.I / N)) := by
  intro x mat y R v z
  have hv (i : I) : y.2.1 i = (((v i).1 : ZMod N),((v i).2 : ZMod N)) :=
    (gridPeriodLift_mod idx.symm (mat.val.mulVec a) (.inl i)).symm
  have hy : y = columnLinear N P Q hQ fixed basis g x :=
    congrArg Prod.fst (orbitGridUnit_split idx (columnLinear N P Q hQ fixed basis) τ g a)
  have hm : y.1 = x.1 := by
    rw [hy,columnLinear_apply,column_formula N P Q hQ fixed basis g]
  have hz (i) : z i = x.1.val • (Z i / N) + Λ (v i) / N := by
    unfold z
    rw [hm, nsmul_eq_mul, add_div, mul_div_assoc]
  have h := orbit_grid_lifted N P Q hQ fixed basis tower q basisL eqQ eqBasis
    p e identify V b (fun i => Z i / N) hb ψ hp hq β row period center idx τ g a v hv
  constructor
  · intro i
    rw [hz]
    exact (h.1 i).symm
  · intro i j l
    rw [hz, hm]
    exact h.2 l

#print axioms gridOrbitMark
end Q484.Height

