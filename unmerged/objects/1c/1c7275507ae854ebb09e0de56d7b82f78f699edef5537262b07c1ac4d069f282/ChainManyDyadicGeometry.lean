import Q484.JointCrystal.ManyBoxGeometry
import Q484.HeightComplex.FrameModel
import Q484.HeightComplex.BadBudget
import Q484.HeightComplex.PrincipalFW

namespace Q484.Height
open Q484.Smooth Q484.Scales Q484.FourierCut Q484.Mixed Q484.CompareFull Q484.Main
open Q484.QuantTheta Q484.Readout Q484.ChartPhysical MarkedProjection
open scoped Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {d k m : ℕ} [NeZero (m^k)] {I : Type} [Fintype I]
    {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))

def ManyDyadicGeometry (A : FrameForms J₀ d) (E : I → EllipticChart J₀)
    (periods : I → FW.Periods) (S : I → Finset ℂ) (ok : G → Prop)
    (p v : ℕ) (r : ℝ) : Prop :=
    ∃ (X : Set (Fin d → ℂ)) (bad : Finset G) (Ω : Set (Fin d → ℝ)) (η ρ δ W : ℝ),
      X = dyadicBallUnion Ω η ρ ∧
      Fintype.card (JetIndex d (jetOrder m)) * bad.card ≤ hpDeleted d (m^k) (jetOrder m) (smoothR m) ∧
      bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card G ∧
      (∀ x ∉ bad, ok x) ∧
      (∀ x ∉ bad, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ) ∧
      (∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) ∧
      1 ≤ W ∧ W ≤ (m : ℝ)^p ∧ 0 < δ ∧
      ((smoothR m)^v)⁻¹ ≤ η ∧ ((smoothR m)^v)⁻¹ ≤ ρ ∧
      (∀ x ∈ X, A.manySafe E x) ∧
      (∀ i, ∀ x ∈ X, FW.away (periods i) (S i) (4*r) (A.z i x)) ∧
      (∀ x : X, ∀ j, ‖A.manyChart E x.val j‖ ≤ W) ∧
      (∀ x ∈ X, ‖A.x x‖ ≤ (smoothR m)^v ∧
        ∀ i, ‖A.t i x - (E i).ζ (A.z i x)‖ ≤ (smoothR m)^v)

theorem ManyDyadicGeometry.unpack {A : FrameForms J₀ d} {E : I → EllipticChart J₀}
    {periods : I → FW.Periods} {S : I → Finset ℂ} {ok : G → Prop}
    {p v : ℕ} {r : ℝ} (h : ManyDyadicGeometry (m := m) (k := k) A E periods S ok p v r) :
    ∃ (X : Set (Fin d → ℂ)) (bad : Finset G) (Ω : Set (Fin d → ℝ)) (η ρ δ W : ℝ),
      (∀ x ∉ bad, ∀ z ∈ Metric.closedBall
        (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) ρ, z ∈ X) ∧
      generatorBalls (A.manyChart E) Ω η ρ W ∧
      Fintype.card (JetIndex d (jetOrder m)) * bad.card ≤ hpDeleted d (m^k) (jetOrder m) (smoothR m) ∧
      bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card G ∧
      (∀ x ∉ bad, ok x) ∧
      (∀ x ∉ bad, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ) ∧
      (∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) ∧
      1 ≤ W ∧ W ≤ (m : ℝ)^p ∧ 0 < δ ∧
      ((smoothR m)^v)⁻¹ ≤ η ∧ ((smoothR m)^v)⁻¹ ≤ ρ ∧
      0 < η ∧ 0 < ρ ∧
      (∀ x ∈ X, A.manySafe E x) ∧
      (∀ i, ∀ x ∈ X, FW.away (periods i) (S i) (4*r) (A.z i x)) ∧
      (∀ x : X, ∀ j, ‖A.manyChart E x.val j‖ ≤ W) ∧
      (∀ x ∈ X, ‖A.x x‖ ≤ (smoothR m)^v ∧
        ∀ i, ‖A.t i x - (E i).ζ (A.z i x)‖ ≤ (smoothR m)^v) := by
  obtain ⟨X,bad,Ω,η,ρ,δ,W,he,hbad,hcard,hgood,hdist,hu,hW,hWp,hδ,hη,hρ,
    hsafe,haway,hchart,hsize⟩ := h
  have hp : 0 < ((smoothR m)^v)⁻¹ := inv_pos.mpr (pow_pos (smoothR_pos m) _)
  have hη₀ := hp.trans_le hη
  have hρ₀ := hp.trans_le hρ
  have mem (x : Fin d → ℝ) (hx : η < Metric.infDist x Ωᶜ)
      (z : Fin d → ℂ) (hz : z ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ) : z ∈ X := by
    rw [he]
    exact ⟨x,hx,hz⟩
  refine ⟨X,bad,Ω,η,ρ,δ,W,?_,?_,hbad,hcard,hgood,hdist,hu,hW,hWp,hδ,hη,hρ,
    hη₀,hρ₀,hsafe,haway,hchart,hsize⟩
  · intro x hx z hz
    exact mem (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) (by linarith [hdist x hx]) z hz
  · intro x hx
    exact ⟨fun j z hz => A.manyAnalytic E z (hsafe z (mem x hx z hz)) j,
      fun z hz j => hchart ⟨z,mem x hx z hz⟩ j⟩

#print axioms ManyDyadicGeometry.unpack
theorem ManyDyadicGeometry.box {A : FrameForms J₀ d} {E : I → EllipticChart J₀}
    {periods : I → FW.Periods} {S : I → Finset ℂ} {ok : G → Prop}
    {p v : ℕ} {r : ℝ} (h : ManyDyadicGeometry (m := m) (k := k) A E periods S ok p v r) :
    Q484.JointCrystal.ManyBoxGeometry (m := m) (k := k) A E ok p v := by
  obtain ⟨X,bad,Ω,η,ρ,δ,W,rfl,hbad,hcard,hgood,hdist,hu,hW,hWp,hδ,hη,hρ,
    hsafe,haway,hchart,hsize⟩ := h
  refine ⟨bad,Ω,η,ρ,δ,W,hcard,hgood,hdist,hu,hW,hWp,hδ,hη,hρ,?_⟩
  intro x hx
  have z := hchart ⟨x,hx⟩
  exact ⟨hsafe x hx,z ((),some (.inl ())),fun i => ⟨z ((),some (.inr (.inl (i,0)))),
    z ((),some (.inr (.inl (i,1)))),z ((),some (.inr (.inl (i,2))))⟩,
    fun i j => ⟨z ((),some (.inr (.inr (⟨i,j⟩,0)))),z ((),some (.inr (.inr (⟨i,j⟩,1)))),
      z ((),some (.inr (.inr (⟨i,j⟩,2))))⟩⟩
#print axioms ManyDyadicGeometry.box
end Q484.Height
