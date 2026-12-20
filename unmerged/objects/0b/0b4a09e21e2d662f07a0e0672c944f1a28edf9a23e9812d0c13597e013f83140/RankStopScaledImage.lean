import Q484.HeightFull.DivisionScaledLabel
import Q484.HeightFull.LabelFixed

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Q484.Upper
noncomputable section

variable {I E B Γ : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup B]
    [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ B]
    {p N : ℕ} [Fact p.Prime] [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

private def scaleScalar (m : ℤ) (x : Col I (PairIndex I) → ZMod N) :
    Col I (PairIndex I) → ZMod N
  | .scalar => m • x .scalar
  | i => x i

private theorem scaleScalar_reduce (h : p ∣ N) (m : ℤ) (x : Col I (PairIndex I) → ZMod N) :
    residueMap _ h (scaleScalar m x) = scaleScalar m (residueMap _ h x) := by
  funext i
  cases i with
  | scalar => exact map_zsmul (ZMod.castHom h (ZMod p)) m (x .scalar)
  | _ => rfl

variable (h : p ∣ N) (P Q : E) (hQ : N • Q = P)
    (fixed : ∀ g : Γ, g • P = P) (b : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)

private theorem scaledColumnProduct (m : ℤ) (g : Γ) (x : Col I (PairIndex I) → ZMod N) :
    scaleScalar m (columnProduct (scaledColumnLinear N P Q hQ fixed b m)
      (pureRepresentation N β) g x) =
    columnProduct (columnLinear N P Q hQ fixed b) (pureRepresentation N β) g
      (scaleScalar m x) := by
  apply (columnSplit I N).injective
  have hs (y : Col I (PairIndex I) → ZMod N) :
      columnSplit I N (scaleScalar m y) =
        ((m • (columnSplit I N y).1.1,(columnSplit I N y).1.2),(columnSplit I N y).2) := rfl
  rw [hs,columnProduct_split,columnProduct_split,hs]
  exact Prod.ext (scaledColumnLinear_intertwine N P Q hQ fixed b m g _) rfl

theorem rankStopScaledImage (e : ZMod p) (m : ℤ) (hm : (m : ZMod p) ≠ 0)
    (image : ∀ (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p), ∃ g : Γ,
      (∀ z : killedBy p B, g • z.val = z.val) ∧
      ∀ x Y, columnSplit I p (reduceRepresentation h
        (columnProduct (columnLinear N P Q hQ fixed b) (pureRepresentation N β)) g
        ((columnSplit I p).symm (x,Y))) = (mOneAct e 1 u c x,Y))
    (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p) :
    ∃ g : Γ, (∀ z : killedBy p B, g • z.val = z.val) ∧
      ∀ x Y, columnSplit I p (reduceRepresentation h
        (columnProduct (scaledColumnLinear N P Q hQ fixed b m) (pureRepresentation N β)) g
        ((columnSplit I p).symm (x,Y))) = (mOneAct e (m : ZMod p) u c x,Y) := by
  obtain ⟨g,hg,act⟩ := image u (fun j => c j / (m : ZMod p))
  refine ⟨g,hg,?_⟩
  let ρ := columnProduct (columnLinear N P Q hQ fixed b) (pureRepresentation N β)
  let σ := columnProduct (scaledColumnLinear N P Q hQ fixed b m) (pureRepresentation N β)
  have comm (x : Col I (PairIndex I) → ZMod p) :
      scaleScalar m (reduceRepresentation h σ g x) = reduceRepresentation h ρ g (scaleScalar m x) := by
    obtain ⟨w,rfl⟩ := residueMap_surjective _ h x
    change scaleScalar m (reduceAut h (σ g) (residueMap _ h w)) =
      reduceAut h (ρ g) (scaleScalar m (residueMap _ h w))
    rw [reduceAut_apply,← scaleScalar_reduce,← scaleScalar_reduce,reduceAut_apply]
    exact congrArg (residueMap _ h) (scaledColumnProduct P Q hQ fixed b β m g w)
  let T := fun z : MOneCoords I (ZMod p) × PureCopies (ZMod p) => ((m • z.1.1,z.1.2),z.2)
  have inj : Function.Injective T := by
    rintro ⟨⟨s,v⟩,y⟩ ⟨⟨t,w⟩,z⟩ eq
    simp only [T,Prod.mk.injEq,zsmul_eq_mul,mul_right_inj' hm] at eq
    exact Prod.ext (Prod.ext eq.1.1 eq.1.2) eq.2
  intro x Y
  apply inj
  change columnSplit I p (scaleScalar m (reduceRepresentation h σ g
    ((columnSplit I p).symm (x,Y)))) = _
  rw [comm]
  have hx : scaleScalar m ((columnSplit I p).symm (x,Y)) =
      (columnSplit I p).symm ((m • x.1,x.2),Y) := by
    apply (columnSplit I p).injective
    change T (columnSplit I p ((columnSplit I p).symm (x,Y))) = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rw [hx]
  unfold ρ
  rw [act]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
  · funext i
    apply Prod.ext <;> simp [T,mOneAct,markShift,zsmul_eq_mul]
  · funext j
    simp only [T,mOneAct,markCentral,zsmul_eq_mul]
    field_simp

end
#print axioms rankStopScaledImage
end Q484.Height
