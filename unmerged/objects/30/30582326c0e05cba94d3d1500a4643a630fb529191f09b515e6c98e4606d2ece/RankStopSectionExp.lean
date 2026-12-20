import Q484.HeightFull.RankStopSectionDoubleGrid
import Q484.SingleCrystal.ChainDoublePoint
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "J" => PairIndex I
theorem rankStopSectionExp {N : ℕ} [NeZero N] (idx : Fin d ≃ Col I J)
    (E₀ : EllipticChart (Labels (upperMarks (I:=I)))) (Λ η : ℤ × ℤ →+ ℂ)
    (z t : I → ℂ) (γ : J → ℂ)
    {E B : Type} [AddCommGroup E] [AddCommGroup B]
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (π : I → E →+ B) (mark : ∀ i : I, upperMarks i → B)
    (proj : ∀ (v : killedBy N E) (i : I), π i v.val = (β.symm ((basis v).1 i)).val)
    {G : Type*} [AddCommGroup G] (exp : ℂ →+ G) (inc : B →+ G)
    (hq : ∀ i, inc (π i Q) = exp (z i / N))
    (hm : ∀ v : ℤ × ℤ, inc (β.symm (v.1,v.2)).val = exp (Λ v / N))
    (hp : ∀ i j, exp (E₀.q (.inl i) j) = inc (mark i j)) :
    let pts := fun y : Multiplicative (Fin d → ZMod N) => manyNodeDoubleRows P₀ Q hQ basis β β idx
      (fun _ a b c => combined ((AddMonoidHom.pi π) a) (fun flag => if flag then c else b)) y.toAdd
    let Z := periodForms ((modeColumns I).trans idx.symm)
      (fullPeriods idx.symm (twistPeriods Λ η) (twistLiftColumns z t) γ) (columnFlip ∘ idx)
    ∃ f : B →+ G, (∀ i j, exp (E₀.q i j) = f (marks mark i j)) ∧
      (∀ y i, exp (Z.z i (hpComplexCenter y)) = f (pts y i)) := by
  intro pts Z
  refine ⟨inc, ?_, ?_⟩
  · rintro (i|i) j
    · exact hp i j
    · exact Empty.elim j
  intro x i
  let f := idx.symm
  let c := columnSplit I N (x.toAdd ∘ f)
  let v := gridPeriodLift f x.toAdd
  let y := curveModelDecode N P₀ Q hQ basis β β (x.toAdd ∘ f)
  let Ω := twistPeriods Λ η
  have blocks : ∀ i : I ⊕ (Bool × Fin 2), manyNodeSplitOmega Ω Ω i = twistPeriods Λ η := by
    rintro (i|⟨_|_,j⟩) <;> rfl
  have eq : manyNodeSplitPeriods f Ω Ω (twistLiftColumns z t) γ = fullPeriods f Ω (twistLiftColumns z t) γ := by
    ext a b
    simp only [manyNodeSplitPeriods,Matrix.of_apply]
    split <;> rfl
  have he : Z.z i (hpComplexCenter x) = ((gridPeriodCount I c.1.1.val i : ℂ) * Sum.elim z (fun _ => 0) i + Λ (v i)) / N := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne N)),mul_comm]
    have h := ((chainDoublePeriodLog f Ω Ω γ (fun _ => Λ) (fun _ => η) blocks z t x.toAdd).2 (fun _ => 0) (fun _ => 0)).1 i
    rw [eq] at h
    exact h
  rw [he]
  have lift := gridPeriodLift_mod f x.toAdd i
  rcases i with i | ⟨_|_,j⟩
  · change _ = inc (π i (curveModelMarked N P₀ y.1))
    unfold y f
    rw [curveBoxDecode_marked P₀ Q hQ idx basis β β π proj]
    change _ = inc (c.1.1.val • π i Q + (β.symm (c.1.2.1 i)).val)
    change (((v (.inl i)).1 : ZMod N), ((v (.inl i)).2 : ZMod N)) = c.1.2.1 i at lift
    rw [← lift,map_add,map_nsmul,hq i,hm]
    simp only [gridPeriodCount,Sum.elim_inl,add_div,mul_div_assoc,map_add]
    rw [← nsmul_eq_mul,map_nsmul]
  · change _ = inc (β.symm (c.2.1 0 j,c.2.1 1 j)).val
    change (((v (.inr (false,j))).1 : ZMod N), ((v (.inr (false,j))).2 : ZMod N)) = (c.2.1 0 j,c.2.1 1 j) at lift
    rw [← lift,hm]
    simp [gridPeriodCount]
  · change _ = inc (β.symm (c.2.2 0 j,c.2.2 1 j)).val
    change (((v (.inr (true,j))).1 : ZMod N), ((v (.inr (true,j))).2 : ZMod N)) = (c.2.2 0 j,c.2.2 1 j) at lift
    rw [← lift,hm]
    simp [gridPeriodCount]
#print axioms rankStopSectionExp
end Q484.Signed.Direct
