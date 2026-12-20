import Q484.Height.BernardiActualLie
import Q484.Height.BernardiShrink
import Q484.Rank.LocalPower

namespace Q484.Height
open Filter Topology
open scoped Classical
local instance smallPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {I : Type} [Fintype I] (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [TopologicalSpace (bernardiFibre W p)] [IsTopologicalAddGroup (bernardiFibre W p)]
    [CompactSpace (bernardiFibre W p)] [T2Space (bernardiFibre W p)]
    [TotallyDisconnectedSpace (bernardiFibre W p)]
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (k : ℕ) (hk : 0 < k)
    (globalLog : ∃ L : bernardiFibre W p →+ ℚ_[p.val], Continuous L ∧
      q = L.comp (bernardiActualPoint W p.val))
    {U : Set (bernardiFibre W p)} {V : Set ℚ_[p.val]}
    (hU : U ∈ 𝓝 0) (hV : V ∈ 𝓝 0)
include hk globalLog hU hV

theorem rankFrameSmallClosure :
    ∃ m : ℕ, 2 ≤ m ∧ k ∣ m ∧ ∀ n : ℕ, m ∣ n →
      ∀ x ∈ AddSubgroup.closure (Set.range P),
        bernardiActualPoint W p.val (n • x) ∈ U ∧ q (n • x) ∈ V := by
  obtain ⟨L,hL,rfl⟩ := globalLog
  have hpre : L ⁻¹' V ∈ 𝓝 0 := hL.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨H,ho,hs⟩ := bernardi_shrink (inter_mem hU hpre)
  obtain ⟨a,ha,hm⟩ := Q484.Rank.simultaneous_multiple H ho
    (fun i => bernardiActualPoint W p.val (P i))
  refine ⟨k * (2*a),by nlinarith [Nat.mul_pos hk ha],dvd_mul_right _ _,?_⟩
  intro n hn
  have hd : a ∣ n := dvd_trans (dvd_mul_of_dvd_right (dvd_mul_left a 2) k) hn
  let f := (bernardiActualPoint W p.val).comp
    (nsmulAddMonoidHom (W.map (Int.castRingHom ℚ)).Point n)
  have sub : AddSubgroup.closure (Set.range P) ≤ H.comap f := by
    apply AddSubgroup.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    change bernardiActualPoint W p.val (n • P i) ∈ H
    obtain ⟨b,hb⟩ := hd
    rw [map_nsmul,hb,Nat.mul_comm,mul_smul]
    exact H.nsmul_mem (hm i) b
  intro x hx
  exact hs (sub hx)

theorem rankFrameSmall :
    ∃ m : ℕ, 2 ≤ m ∧ k ∣ m ∧ ∀ i,
      bernardiActualPoint W p.val (m • P i) ∈ U ∧ q (m • P i) ∈ V := by
  obtain ⟨m,hm,hd,hs⟩ := rankFrameSmallClosure W p q P k hk globalLog hU hV
  exact ⟨m,hm,hd,fun i => hs m (dvd_refl _) _ (AddSubgroup.subset_closure ⟨i,rfl⟩)⟩

#print axioms rankFrameSmallClosure
#print axioms rankFrameSmall
end Q484.Height
