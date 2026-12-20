import Q484.HeightFull.OrbitShiftArch
import Q484.HeightComplex.PoleMarks
namespace Q484.HeightFull
open Q484.Crystal Q484.Height Q484.Height.MarkedProjection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {T : Type} [AddCommGroup T]

theorem markedArchBad {P : Type} [Fintype P] (π : ℂ →+ T) (pts : Rows → J → T)
    (pole : J → P → ℂ) (ω₁ ω₂ : ℂ)
    (ker : ∀ z, π z = 0 → ∃ k l : ℤ, z = (k:ℝ) • ω₁ + (l:ℝ) • ω₂)
    (u v : ℂ →L[ℝ] ℝ) (hu : u ω₁ = 1) (hu' : u ω₂ = 0)
    (hv : v ω₁ = 0) (hv' : v ω₂ = 1)
    {C ε δ : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (cu : ‖u‖ ≤ C) (cv : ‖v‖ ≤ C)
    (hd : δ ≤ 1) (hsmall : 16*C*ε*N ≤ 1) (hN : Fintype.card P*Fintype.card J ≤ N)
    (digits : ∀ x : Rows, ∃ (shift : J → ℂ) (perm : J → Equiv.Perm A),
      ∀ (a : J → A) j, let z := perm j (orbitShiftPair e j (x+orbitShiftRow e a))
      π (shift j + ((z.1.val:ℝ)/N) • ω₁ + ((z.2.val:ℝ)/N) • ω₂) = pts (x+orbitShiftRow e a) j) :
    ∃ bad : Finset Rows, (∀ x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad).card *
      ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (J → A)) ∧
    ∀ y ∉ bad, ∀ j z, π z = pts y j → ∀ p, 8*ε ≤ dist z (pole j p) := by
  let bad := univ.filter fun y : Rows => ∃ j z, π z = pts y j ∧ ∃ p, dist z (pole j p) < 8*ε
  refine ⟨bad,?_,?_⟩
  · intro x
    obtain ⟨shift,perm,rep⟩ := digits x
    apply orbitShiftArch e bad x shift pole ω₁ ω₂ u v hu hu' hv hv' hC hε cu cv hd hsmall hN perm
    intro a ha
    obtain ⟨j,z,hz,p,hp⟩ := (mem_filter.mp ha).2
    let t := perm j (orbitShiftPair e j (x+orbitShiftRow e a))
    let w := shift j + ((t.1.val:ℝ)/N) • ω₁ + ((t.2.val:ℝ)/N) • ω₂
    have hw : π w = pts (x+orbitShiftRow e a) j := rep a j
    obtain ⟨k,l,hl⟩ := ker (w-z) (by rw [map_sub,hw,hz,sub_self])
    refine ⟨j,p,k,l,?_⟩
    change dist w _ < _
    rw [add_assoc,← hl,dist_eq_norm]
    rw [dist_eq_norm] at hp
    convert hp using 2
    abel
  · intro y hy j z hz p
    exact le_of_not_gt fun h => hy (mem_filter.mpr ⟨mem_univ _,j,z,hz,p,h⟩)
#print axioms markedArchBad
end
end Q484.HeightFull
