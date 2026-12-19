import Q484.SingleCrystal.ChainManyBadEventually
import Q484.SingleCrystal.ChainManyPhysical
import Q484.JointCrystal.CurveBoxMass
import Q484.JointCrystal.ManyPairForms
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.Scales Q484.Smooth Q484.FourierCut Filter
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Q484.CrystalFull.Letter ι) (A : Q484.CrystalFull.Frame ℂ)
  (U : ι → Q484.CrystalFull.Frame ℂ)

theorem manyPairRow_single (i : Option ι × Fin 2) (r b : Fin 2) :
    manyPairRow h A U i r (Pi.single (h.symm (i.1,b,i.2)) 1) =
      (2 * Real.pi * Complex.I) * (i.1.elim A U)⁻¹ r b := by
  fin_cases b <;> simp [manyPairRow,Pi.single_apply,smul_eq_mul]

theorem manyPairGeometry
    (E : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (periods : Option ι × Fin 2 → FW.Periods)
    (ha : ∀ i : Option ι × Fin 2, (2 * Real.pi * Complex.I) * (i.1.elim A U)⁻¹ 0 0 = (periods i).a)
    (hb : ∀ i : Option ι × Fin 2, (2 * Real.pi * Complex.I) * (i.1.elim A U)⁻¹ 0 1 = (periods i).b)
    (simple : ∀ i z, (E i).S z = 0 → deriv (E i).S z ≠ 0)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ t, z = FW.period (periods i) t)
    {m D : ℕ → ℕ} (paper : PaperScale m D) {k v : ℕ} (hk : 1 ≤ k) (hv : 154 ≤ v) :
    ∀ᶠ i in atTop, ∀ [NeZero (m i^k)],
      ∃ (bad : Finset (Fin d → ZMod (m i^k))) (Ω : Set (Fin d → ℝ)) (η : ℝ),
        0 < η ∧ (smoothR (m i)^((v:ℝ)+1))⁻¹ ≤ η ∧
        bad.card * ⌊smoothR (m i)⌋₊^40 ≤ Fintype.card (Fin d → ZMod (m i^k)) ∧
        (∀ y ∉ bad, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d (m i^k) y)) Ωᶜ) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1-δ) ∧
        generatorBalls ((manyPairForms h A U).manyChart E) Ω η
          (smoothR (m i)^((v:ℝ)+1))⁻¹ ((2:ℝ)^⌈smoothR (m i)^2⌉₊) := by
  let B := manyPairForms h A U
  let S := fun _ : Option ι × Fin 2 => ({0} : Finset ℂ)
  have axes : ∀ i, ∃ a b : Fin d, a ≠ b ∧
      (B.z i (Pi.single a 1) = (periods i).a ∨ B.z i (Pi.single a 1) = -(periods i).a) ∧
      (B.z i (Pi.single b 1) = (periods i).b ∨ B.z i (Pi.single b 1) = -(periods i).b) := by
    intro i
    refine ⟨h.symm (i.1,0,i.2),h.symm (i.1,1,i.2),by simp,
      Or.inl ((manyPairRow_single h A U i 0 0).trans (ha i)),
      Or.inl ((manyPairRow_single h A U i 0 1).trans (hb i))⟩
  have hd : 0 < d := (Nat.zero_le _).trans_lt (h.symm (none,0,0)).isLt
  filter_upwards [paper.m_top.eventually (hp_many_geometry_eventually B E periods S axes hd
    (le_refl 1) hv), paper.m_top.eventually (B.manyPhysical E periods S simple zeros
      (fun _ => Finset.mem_singleton_self _) (fun _ j => Empty.elim j) (fun _ j => Empty.elim j) hv),
    curveBoxMass paper 1] with i geom phys mass
  intro inst
  have g := geom k hk (fun _ => True) (fun _ _ => trivial) phys
  obtain ⟨bad,Ω,η,hbad,_,hpoint,hη,hr,hbox,balls⟩ := manyBoxGeometry g.box mass.1 mass.2
  exact ⟨bad,Ω,η,hη,hr,hbad,hpoint,hbox,balls⟩
#print axioms manyPairRow_single
#print axioms manyPairGeometry
end Q484.JointCrystal
