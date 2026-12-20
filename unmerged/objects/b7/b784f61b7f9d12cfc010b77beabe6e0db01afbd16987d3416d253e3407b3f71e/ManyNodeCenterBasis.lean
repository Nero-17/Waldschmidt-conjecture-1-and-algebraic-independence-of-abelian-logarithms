import Q484.HeightFull.OrbitCoverCenterLines
import Q484.JointCrystal.ManyNodeCenterJet
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Height.PointBiextension Q484.Height.ComplexFactor
open Q484.Smooth Q484.Arch Q484.Readout Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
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


variable [NeZero N] {d : ℕ}

def manyNodeCenterLift (j : PairIndex I) : T →+ D.H (P j.val.2) where
  toFun x := ψ j ((e x).val.2 j)
  map_zero' := by rw [map_zero]; exact map_zero (ψ j)
  map_add' x y := by rw [map_add]; exact map_add (ψ j) _ _

local notation "G" => Multiplicative (Fin d → ZMod N)
include V hn hq hw hp hi e in
theorem manyNodeCenterBasis
    (hβ : ∀ v : ℤ × ℤ, ι (identify (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N))
    (hζ : ∀ a, algebraMap L ℂ ((ζ.symm a).val.toMul : L) = ZMod.stdAddChar a) :
    ∃ (line : ∀ j, ((ZMod N × ZMod N) × ZMod N) ≃+ killedBy N (H j))
      (basis : killedBy N T ≃+ TorsionCoords I N),
      (∀ j a m, p j (line j (a,m)).val = (β.symm a).val) ∧
      (∀ j m, (line j (0,m)).val = incMap j (ζ.symm m).val) ∧
      (∀ x i, (e (basis.symm x).val).val.1 i = (β.symm (x.1 i)).val) ∧
      (∀ x j, (e (basis.symm x).val).val.2 j = (line j (x.1 j.val.1,x.2 j)).val) ∧
    ∀ (h : Fin d ≃ Col I (PairIndex I)) (Q : T) (j : PairIndex I) (z : ℂ),
    ι (identify (p j ((e Q).val.2 j))) = u (z/N) →
    ∀ (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
    (dir : Matrix (Fin d) (Fin d) ℂ) (t : Fin d → ℤ) (J : ℕ),
    let l := h.symm (.center j)
    let c := stationJetCoeff (fun x : Fin d → ZMod N =>
      manyNodeCenterValue V Q basis h j.val.1 (P j.val.2) z (w j.val.2) (N • w j.val.2)
        (manyNodeCenterLift p e P ψ j) (curveBoxTransport M hM x) ^ (-(t l)))
        (fun _ => manyNodeAxisFlow dir t l)
    shiftedJet (jetIndices d J) (manyNodeJetOrder J (Multiplicative.toAdd : G ≃ _)
      Multiplicative.toAdd.bijective) 1 c =
    globalShiftLetter J (manyNodeAxisPhase M hM t l) (manyNodeAxisFlow dir t l) := by
  obtain ⟨line,basis,proj,inc,row,col,values⟩ :=
    center_line_basis p incMap e identify V P q N hn hq w hw ψ hp hi β ζ
  refine ⟨line,basis,proj,inc,row,col,?_⟩
  intro h Q j z hz M hM dir t J
  refine manyNodeCenterJet V Q basis h j.val.1 ⟨j.val.2,j.property⟩ (P j.val.2) z
    (w j.val.2) (N • w j.val.2) (manyNodeCenterLift p e P ψ j) ?_ ?_ ?_ ?_ M hM dir t J
  · rw [← hq,map_nsmul,hw,map_nsmul]
  · exact (congrArg ι (hp j _)).trans hz
  · intro x v hv
    change ι (D.π _ (ψ j ((e (basis.symm x).val).val.2 j))) = _
    rw [hp,col,proj,← hv]
    exact hβ v
  · intro x v hv
    have hv' := values x j v (by rw [← hv]; exact hβ v)
    rw [hζ] at hv'
    refine hv'.trans ?_
    rw [Complex.exp_add,ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    congr 2
    ring
#print axioms manyNodeCenterBasis
end
end Q484.JointCrystal
