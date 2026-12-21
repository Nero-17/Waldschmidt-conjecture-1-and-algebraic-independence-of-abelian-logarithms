import Q484.HeightFull.Rank61SingleAxes
import Q484.HeightFull.ChosenGeneratorPhysical

open Filter
namespace Q484.HeightGrid
open Q484.Crystal Q484.FourierCut Q484.Height Q484.Height.MarkedProjection Q484.Smooth
open Q484.Scales Q484.Readout Q484.ChartPhysical Q484.Main Q484.QuantTheta Q484.Mixed Q484.CompareFull
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] {d D : ℕ}
    {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K i)]

def singleLift (π : Fin D → Fin d) : (Fin d → ℂ) →ₗ[ℂ] (Fin D → ℂ) where
  toFun x := x ∘ π
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def singleForms (π : Fin D → Fin d) (A : FrameForms K D) : FrameForms K d where
  x := A.x.comp (singleLift π)
  z i := (A.z i).comp (singleLift π)
  t i := (A.t i).comp (singleLift π)
  γ i j := (A.γ i j).comp (singleLift π)

theorem rank61SinglePhysical [∀ i, IsEmpty (K i)]
    (e : Fin d ≃ SingleCol I J) (f : Fin D ≃ Col I J)
    (n : ℕ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (P : FW.Periods) (ha : (Ω (1,0)).1 = P.a) (hb : (Ω (0,1)).1 = P.b)
    (E : EllipticChart K) (simple : ∀ z, E.S z = 0 → deriv E.S z ≠ 0)
    (zeros : ∀ z, E.S z = 0 → ∃ k, z = FW.period P k)
    {p v : ℕ} (hd : 0 < d) (hp : 1 ≤ p) (hv : 154 ≤ v) :
    let π := fun j => e.symm (collapseCol (f j))
    let h : RingHom.id ℂ (n:ℂ) ≠ 0 := by simpa using hn
    let A := chosenGeneratorForms (H:=K) f (RingHom.id ℂ) n h Ω U hτ
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
      ∃ (bad : Finset (Multiplicative (Fin d → ZMod (m^k)))) (S : Set (Fin d → ℝ)) (η δ W : ℝ),
      bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      (∀ x ∉ bad, ∀ i, E.S (A.z i (hpComplexCenter x ∘ π)) ≠ 0) ∧
      (∀ x ∉ bad, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Sᶜ) ∧
      (∀ x ∈ S, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) ∧ 0 < δ ∧
      ((smoothR m)^v)⁻¹ ≤ η ∧ 1 ≤ W ∧ W ≤ max ((m:ℝ)^p) C ∧
      (∀ x : Fin d → ℝ, η < Metric.infDist x Sᶜ →
        ∀ i, E.S (A.z i ((fun j => (x j : ℂ)) ∘ π)) ≠ 0) ∧
      generatorBalls (fun y => chosenGeneratorChart E f (RingHom.id ℂ) n h Ω U hτ (y ∘ π))
        S η ((smoothR m)^v)⁻¹ W := by
  intro π h A
  let B := singleForms π A
  let S : I ⊕ (Fin 2 ⊕ Fin 2) → Finset ℂ := fun _ => {0}
  let γ := fun j b => (chosenGeneratorGamma f (RingHom.id ℂ) n h Ω U hτ j b).comp (singleLift π)
  obtain ⟨C,hC,hu⟩ := chosenChartUniform (K:=K) γ
  have hb' : (fun y => chosenGeneratorChart E f (RingHom.id ℂ) n h Ω U hτ (y ∘ π)) =
      chosenChart B E γ := by
    rw [chosenGeneratorChart_eq]
    funext y j
    rcases j with _ | (_ | ⟨j,b⟩) <;> rfl
  rw [hb']
  refine ⟨C,hC,?_⟩
  filter_upwards [chosen_geometry_eventually B E P S
    (rank61SingleAxes (K:=K) e f (RingHom.id ℂ) n hn h Ω U hτ P ha hb) hd hp hv,
    B.physical E P S simple zeros (fun _ => by simp [S])
      (fun i j => isEmptyElim j) (fun i j => isEmptyElim j) hv,
    smooth_top.eventually (eventually_ge_atTop 1)] with m hm phys hs
  intro k hk nz
  let ok := fun x : HpGrid d (m^k) => ∀ i, E.S (B.z i (hpComplexCenter x)) ≠ 0
  have good : ∀ x, (∀ i, ∀ u ∈ S i, ∀ t, B.z i (hpComplexCenter x) - u ≠ FW.period P t) → ok x := by
    intro x hx i hi
    obtain ⟨t,ht⟩ := zeros _ hi
    exact hx i 0 (by simp [S]) t (by rw [sub_zero]; exact ht)
  obtain ⟨X,bad,Y,η,ρ,δ,W,he,_,hc,hg,ht,hi,hW,hWp,hδ,hη,hρ,hsafe,_,hchart,_⟩ := hm k hk ok good phys
  have hr : 0 < ((smoothR m)^v)⁻¹ := inv_pos.mpr (pow_pos (smoothR_pos m) _)
  have mem (x : Fin d → ℝ) (hx : η < Metric.infDist x Yᶜ)
      (z : Fin d → ℂ) (hz : z ∈ Metric.closedBall (fun j => (x j : ℂ)) ((smoothR m)^v)⁻¹) : z ∈ X := by
    rw [he]
    exact ⟨x,hx,Metric.closedBall_subset_closedBall hρ hz⟩
  refine ⟨bad,Y,η,δ,max W C,hc,hg,ht,hi,hδ,hη,hW.trans (le_max_left _ _),
    max_le_max hWp le_rfl,?_,?_⟩
  · intro x hx
    exact (hsafe _ (mem x hx _ (Metric.mem_closedBall_self hr.le))).1
  · apply hu B E (hr.trans_le hη) (inv_le_one_of_one_le₀ (one_le_pow₀ hs))
    · intro x hx i
      exact ⟨hδ.le.trans (hi x hx i).1,(hi x hx i).2.trans (sub_le_self _ hδ.le)⟩
    · intro x hx
      exact ⟨fun j z hz => B.analytic E z (hsafe z (mem x hx z hz)) j,
        fun z hz j => hchart ⟨z,mem x hx z hz⟩ j⟩
#print axioms rank61SinglePhysical
end
end Q484.HeightGrid