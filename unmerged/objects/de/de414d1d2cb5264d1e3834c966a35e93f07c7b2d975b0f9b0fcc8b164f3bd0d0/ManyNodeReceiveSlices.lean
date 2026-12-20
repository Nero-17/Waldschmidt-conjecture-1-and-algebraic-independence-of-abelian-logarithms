import Q484.JointCrystal.ManyNodeReceiveDouble
namespace Q484.JointCrystal
open Q484.Height.SigmaPeriods Q484.Height Q484.HeightFull Q484.HeightDisk Q484.Crystal WeierstrassCurve.Affine Finset
open scoped Classical
set_option maxHeartbeats 2200000
variable {L F V B Cp : Type} [Field L] [Field F] [CharZero F] [Algebra L F]
     [AddCommGroup B] [NontriviallyNormedField Cp] [CharZero Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp]
open Q484.Height.MarkedProjection Q484.Height.MarkedUnit
theorem manyNodeCurveSliceOfModel (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (g₂ g₃ : L) (σ : V → F →+* Cp) (aff : B →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (M : WeierstrassCurve F) [M.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0)
    (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0)
    (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M.c₆/864)
    (a1 : ∀ v, ‖σ v M.a₁‖ ≤ 1) (a2 : ∀ v, ‖σ v M.a₂‖ ≤ 1)
    (a3 : ∀ v, ‖σ v M.a₃‖ ≤ 1) (a4 : ∀ v, ‖σ v M.a₄‖ ≤ 1)
    (a6 : ∀ v, ‖σ v M.a₆‖ ≤ 1)
    {N : ℕ} [NeZero N] (cop : ¬p ∣ N)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (v : V) (Y : B)
    (e : Equiv.Perm (Fin 2 → ZMod N)) {J : Type} [Fintype J]
    (mark : J → B) (aux : J → Fin 3 → B)
    (u t : J → L) (hn : ∀ j, (2:ℕ) • aff (mark j) ≠ 0)
    (hu : ∀ j, markedX (aff (mark j)) = algebraMap L F (u j))
    (ht : ∀ j, markedY (aff (mark j)) = algebraMap L F (t j))
    (C : ℝ) (hc : 0 ≤ C) (hp : (p:ℝ)^12 ≤ Real.exp C)
    (fixed : ∀ j, ‖σ v (algebraMap L F (curveCoefficient (K:=fun _ : Unit => J)
      (fun _ => g₂) (fun _ => g₃) (fun _ => u) (fun _ => t) j))‖ ≤ Real.exp C) :
    ManyNodeCurveSlice (W:=markedShort g₂ g₃) (σ v) p C
      (fun z => aff (Y + curveBoxTorsion β (e z))) (fun j => aff (mark j)) := by
  obtain ⟨bad,hb,run⟩ := manyNodeReceiveCurve p g₂ g₃ σ aff inj M h1 h2 h3 h4 h6
    a1 a2 a3 a4 a6 cop β v Y e mark aux u t hn hu ht C hc hp fixed
  refine ⟨bad,hb,?_⟩
  intro z hz
  obtain ⟨_,hx,hy,hi,_⟩ := run z hz
  exact ⟨hx,hy,hi⟩
theorem manyNodePureSliceOfModel (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (g₂ g₃ : L) (σ : V → F →+* Cp) (aff : B →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (M : WeierstrassCurve F) [M.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0)
    (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0)
    (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M.c₆/864)
    (a1 : ∀ v, ‖σ v M.a₁‖ ≤ 1) (a2 : ∀ v, ‖σ v M.a₂‖ ≤ 1)
    (a3 : ∀ v, ‖σ v M.a₃‖ ≤ 1) (a4 : ∀ v, ‖σ v M.a₄‖ ≤ 1)
    (a6 : ∀ v, ‖σ v M.a₆‖ ≤ 1)
    {N : ℕ} [NeZero N] (cop : ¬p ∣ N)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (v : V)
    (C : ℝ) (hc : 0 ≤ C) (hp : (p:ℝ)^12 ≤ Real.exp C)
    (fixed : ∀ j, ‖σ v (algebraMap L F (curveCoefficient (K:=fun _ : Unit => Empty)
      (fun _ => g₂) (fun _ => g₃) (fun _ j => j.elim) (fun _ j => j.elim) j))‖ ≤ Real.exp C) :
    ManyNodeCurveSlice (W:=markedShort g₂ g₃) (σ v) p C
      (fun z => aff (curveBoxTorsion β z)) (fun j : Empty => j.elim) := by
  have emp : (fun j : Empty => aff (Empty.elim j)) = (fun j : Empty => Empty.elim j) :=
    funext fun j => j.elim
  simpa only [zero_add,Equiv.refl_apply,emp] using
    manyNodeCurveSliceOfModel p g₂ g₃ σ aff inj M h1 h2 h3 h4 h6
      a1 a2 a3 a4 a6 cop β v 0 (Equiv.refl _) (fun j : Empty => j.elim)
      (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
      (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) C hc hp fixed
#print axioms manyNodeCurveSliceOfModel
#print axioms manyNodePureSliceOfModel
end Q484.JointCrystal

