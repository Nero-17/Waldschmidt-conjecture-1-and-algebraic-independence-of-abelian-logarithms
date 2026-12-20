import Q484.JointCrystal.ManyPairGeometry
import Q484.SingleCrystal.ChainManyModeData
import Q484.HeightComplex.FactorModeSplit
namespace Q484.JointCrystal
open Q484.Height Q484.Height.ComplexFactor Q484.CompareFull Q484.Height.MarkedProjection Q484.Scales Q484.Smooth Q484.FourierCut Filter
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Q484.CrystalFull.Letter ι) (A : Q484.CrystalFull.Frame ℂ)
  (U : ι → Q484.CrystalFull.Frame ℂ)


theorem manyPairModeTorColumns {I : Type} {n : ℕ}
    (P₀ : Matrix (Fin n) (Fin n) ℂ) (e : AnalyticIndex (fun _ : I => Empty) ≃ Fin n) :
    modeTorColumns P₀ e := fun _ j => Empty.elim j

theorem manyPairModeGeometry
    (E : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (periods : Option ι × Fin 2 → FW.Periods)
    (ha : ∀ i : Option ι × Fin 2, (2 * Real.pi * Complex.I) * (i.1.elim A U)⁻¹ 0 0 = (periods i).a)
    (hb : ∀ i : Option ι × Fin 2, (2 * Real.pi * Complex.I) * (i.1.elim A U)⁻¹ 0 1 = (periods i).b)
    {n : ℕ} {P₀ : Matrix (Fin n) (Fin n) ℂ}
    {e : AnalyticIndex (fun _ : Option ι × Fin 2 => Empty) ≃ Fin n}
    {S : Option ι × Fin 2 → Finset ℂ} (data : FW.ManyModeData E e P₀ periods S)
    {p v : ℕ} (hp : 1 ≤ p) (hv : 154 ≤ v) :
    modeTorColumns P₀ e ∧ ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
      ∀ ok : HpGrid d (m^k) → Prop,
      (∀ x, (∀ i, ∀ u ∈ S i, ∀ t,
        (manyPairForms h A U).z i (hpComplexCenter x) - u ≠ FW.period (periods i) t) → ok x) →
      ManyDyadicGeometry (m := m) (k := k) (manyPairForms h A U) E periods S ok p v
        ((smoothR m^v)⁻¹) := by
  refine ⟨manyPairModeTorColumns P₀ e,?_⟩
  let B := manyPairForms h A U
  have axes : ∀ i, ∃ a b : Fin d, a ≠ b ∧
      (B.z i (Pi.single a 1) = (periods i).a ∨ B.z i (Pi.single a 1) = -(periods i).a) ∧
      (B.z i (Pi.single b 1) = (periods i).b ∨ B.z i (Pi.single b 1) = -(periods i).b) := by
    intro i
    refine ⟨h.symm (i.1,0,i.2),h.symm (i.1,1,i.2),by simp,
      Or.inl ((manyPairRow_single h A U i 0 0).trans (ha i)),
      Or.inl ((manyPairRow_single h A U i 0 1).trans (hb i))⟩
  have hd : 0 < d := (Nat.zero_le _).trans_lt (h.symm (none,0,0)).isLt
  filter_upwards [hp_many_geometry_eventually B E periods S axes hd hp hv,
    B.manyPhysical E periods S (fun i => (data.sigma i).simple) data.zeros data.origin
      (fun _ j => Empty.elim j) (fun _ j => Empty.elim j) hv] with m geom phys
  intro k hk inst ok hok
  exact geom k hk ok hok phys

#print axioms manyPairModeTorColumns
#print axioms manyPairModeGeometry
end Q484.JointCrystal
