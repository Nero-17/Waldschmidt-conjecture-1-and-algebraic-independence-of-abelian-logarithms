import Q484.Stopping.ActualSmaller
import N13Relabel
namespace Q484.Stopping
open Q484.Main
open scoped Classical
set_option maxHeartbeats 1500000
theorem u10_arbitrary_relabel {κ : Type} [Fintype κ] (e : κ) (pool : Finset ℕ)
    [∀ p : ↥pool, Fact p.val.Prime] {N q : ℕ} [NeZero N]
    (hqN : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N) (F : Set (κ → ℤ))
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)
    (γ : (κ → ZMod N) ≃+ (κ → ZMod N))
    (d : ℕ) (x : Fin d → κ → ZMod N) (T : AddSubgroup (κ → ZMod N))
    (hT : T ≤ AddSubgroup.closure (Set.range x))
    (lt : d < Module.finrank ℤ (integralSolutions F)) :
    let S := samplingSubgroup e pool hqN hd (fun p => pulledGraph (h p) (z p))
    (∏ l ∈ pool, l) ^ (Module.finrank ℤ (integralSolutions F) - d) ≤
      (S.map γ.toAddMonoidHom ⊔ T).index ∧
    (∏ l ∈ pool, l) ≤ (S.map γ.toAddMonoidHom ⊔ T).index := by
  intro S
  rw [Q484.N13Relabel.transport_index]
  have moved : T.map γ.symm.toAddMonoidHom ≤
      AddSubgroup.closure (Set.range (fun i => γ.symm (x i))) := by
    rintro _ ⟨v,hv,rfl⟩
    have le : AddSubgroup.closure (Set.range x) ≤
        (AddSubgroup.closure (Set.range (fun i => γ.symm (x i)))).comap γ.symm.toAddMonoidHom := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      exact AddSubgroup.subset_closure ⟨i,rfl⟩
    exact le (hT hv)
  have bound := actual_smaller_index e pool hqN hd F (G := ℤˣ) B h
    (fun _ => 1) 1 z (AddEquiv.refl _) (fun _ _ => rfl)
    d (fun i => γ.symm (x i)) _ moved
  have hid : S.map (AddEquiv.refl _).toAddMonoidHom = S := by
    ext v
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · exact fun hv => ⟨v,hv,rfl⟩
  unfold S at hid
  rw [hid] at bound
  refine ⟨bound, le_trans ?_ bound⟩
  apply Nat.le_self_pow
  omega
end Q484.Stopping
