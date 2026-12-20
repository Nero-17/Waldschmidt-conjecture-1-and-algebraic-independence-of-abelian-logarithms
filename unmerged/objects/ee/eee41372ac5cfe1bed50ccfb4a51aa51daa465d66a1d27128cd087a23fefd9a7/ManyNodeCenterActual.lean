import Q484.JointCrystal.ManyNodeCenterTranslate
import Q484.JointCrystal.ManyNodeAllFrequency
import Q484.JointCrystal.ManyNodeJetOrder
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Height.PointBiextension Q484.Height.ComplexFactor
open Q484.Upper Q484.Smooth Q484.Arch Q484.Readout Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {A C L U I : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
    [AddCommGroup U] [LinearOrder I] {N d : ℕ} [NeZero N]
    {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
    (V : D.Coordinates ι u Λ η)
    (q : U) (basis : killedBy N U ≃+ TorsionCoords I N)
    (h : Fin d ≃ Col I (PairIndex I)) (i : I) (j : upperMarks i)
    (b : A) (z w r : ℂ) (lift : U →+ D.H b)
    (hb : ι b = u r) (hq : ι (D.π b (lift q)) = u (z / N))
    (period : ∀ (x : TorsionCoords I N) (v : ℤ × ℤ),
      ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
        ι (D.π b (lift (basis.symm x).val)) = u (Λ v / N))
    (center : ∀ (x : TorsionCoords I N) (v : ℤ × ℤ),
      ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
      V.value b (lift (basis.symm x).val) (Λ v / N) r =
        Complex.exp (-(η v * w) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N)))

local notation "G" => Multiplicative (Fin d → ZMod N)
variable {Γ A₀ A₁ : Type} [Group Γ] [AddCommGroup A₀] [AddCommGroup A₁]
  [DistribMulAction Γ U] [DistribMulAction Γ A₀] [DistribMulAction Γ A₁]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (P : U) (div : N • q = P) (fixed : ∀ g : Γ, g • P = P)
  (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β : killedBy N A₁ ≃+ ZMod N × ZMod N)

include hb hq period center in
theorem manyNodeCenterActual (g : Γ) (dir : Matrix (Fin d) (Fin d) ℂ)
    (t : Fin d → ℤ) (J : ℕ) :
    let ρ := columnProduct (columnLinear N P q div fixed basis) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let l := h.symm (.center ⟨(i,j.val),j.property⟩)
    let phase := fun x : Fin d → ZMod N =>
      let y := curveBoxTransport M.val M.isUnit x
      let m := (columnSplit I N (y ∘ h.symm)).1
      let v := gridPeriodLift h.symm y (.inl i)
      (V.value b (lift (g • orbitMarkedPoint q basis (x ∘ h.symm)))
        (((m.1.val : ℂ) * z + Λ v) / N) r /
        V.value b (lift q) (z / N) r ^ m.1.val * Complex.exp (η v * w)) ^ (-(t l))
    shiftedJet (jetIndices d J) (manyNodeJetOrder J (Multiplicative.toAdd : G ≃ _)
      Multiplicative.toAdd.bijective) 1 (stationJetCoeff phase (fun _ => manyNodeAxisFlow dir t l)) =
    globalShiftLetter J (manyNodeAxisPhase M.val M.isUnit t l) (manyNodeAxisFlow dir t l) := by
  intro ρ M l phase
  have hp : phase = fun x => manyNodeCenterValue V q basis h i b z w r lift
      (curveBoxTransport M.val M.isUnit x) ^ (-(t l)) := by
    funext x
    have tr := manyNodeCenterTranslate h P q div fixed basis β₀ β g x
    unfold phase
    rw [← tr]
    rfl
  rw [hp]
  exact manyNodeCenterJet V q basis h i j b z w r lift hb hq period center M.val M.isUnit dir t J
#print axioms manyNodeCenterActual
end
end Q484.JointCrystal
