import Q484.HeightFull.OrbitShiftRates
import Q484.HeightComplex.BadLattice
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)

theorem orbitShiftArch {P : Type} [Fintype P] (bad : Finset Rows) (x : Rows)
    (shift : J → ℂ) (pole : J → P → ℂ) (ω₁ ω₂ : ℂ)
    (u v : ℂ →L[ℝ] ℝ) (hu : u ω₁ = 1) (hu' : u ω₂ = 0)
    (hv : v ω₁ = 0) (hv' : v ω₂ = 1)
    {C ε δ : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (cu : ‖u‖ ≤ C) (cv : ‖v‖ ≤ C)
    (hd : δ ≤ 1) (hsmall : 16*C*ε*N ≤ 1) (hN : Fintype.card P*Fintype.card J ≤ N)
    (perm : J → Equiv.Perm A)
    (cover : ∀ a : J → A, x + orbitShiftRow e a ∈ bad →
      ∃ j p, ∃ k l : ℤ, let z := perm j (orbitShiftPair e j (x+orbitShiftRow e a));
        dist (shift j + ((z.1.val:ℝ)/N) • ω₁ + ((z.2.val:ℝ)/N) • ω₂)
          (pole j p + (k:ℝ) • ω₁ + (l:ℝ) • ω₂) < 8*ε) :
    (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad).card * ⌊(N:ℝ)^δ⌋₊ ≤
      Fintype.card (J → A) := by
  obtain ⟨s,hs,hm⟩ := bad_lattice_loci (N:=N) shift pole ω₁ ω₂ u v hu hu' hv hv'
    hC hε cu cv hd hsmall hN
  refine orbitShiftRate e bad x _ (fun j => (s j).map (perm j).symm.toEmbedding)
    (by simpa only [card_map] using hs) ?_
  intro a h
  obtain ⟨j,p,k,l,hj⟩ := cover a h
  exact ⟨j,mem_map.mpr ⟨_,hm j _ p k l hj,(perm j).symm_apply_apply _⟩⟩

end
#print axioms orbitShiftArch
end Q484.Height

