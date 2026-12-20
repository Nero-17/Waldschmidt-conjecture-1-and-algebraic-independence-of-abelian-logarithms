import Q484.NodeVary.StoppingRelabel
import Q484.QuantFull.SideBudget
namespace Q484.Height
open Q484.Main Q484.QuantTheta Q484.MovingCompare Q484.Stopping Q484.Tensor
open Q484.Upper Q484.NodeVary Module
open scoped Classical
set_option maxHeartbeats 1800000

theorem orbitSmallerIndex {κ J : Type} {N w D : ℕ} (idx : J ≃ κ)
    (S : AddSubgroup (κ → ZMod N))
    (hi : ∀ (γ : CoordinateAut κ N) (U : Submodule ℚ (κ → ℚ)), finrank ℚ U < w →
      D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
        (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index)
    (γ : CoordinateAut J N) (U : Submodule ℚ (J → ℚ)) (hu : finrank ℚ U < w) :
    D ≤ ((S.map (permute idx N).toAddMonoidHom).map γ.toAddEquiv.toAddMonoidHom ⊔
      (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index := by
  let σ : (κ → ZMod N) ≃ₗ[ZMod N] (J → ZMod N) :=
    { permute idx N with map_smul' := fun _ _ => rfl }
  let τ : U ≃ₗ[ℚ] pull idx.symm U :=
    { toFun := fun u => ⟨u.val ∘ idx.symm, by
        change (u.val ∘ idx.symm) ∘ idx ∈ U
        simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using u.property⟩
      invFun := fun u => ⟨u.val ∘ idx,u.property⟩
      left_inv := by intro u; ext j; simp
      right_inv := by intro u; ext j; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← permutedIndex idx.symm U]
  rw [AddSubgroup.map_map,AddSubgroup.map_map]
  exact hi ((σ.trans γ).trans σ.symm) (pull idx.symm U) (τ.finrank_eq ▸ hu)

theorem orbitConditionedIndex {κ : Type} [Fintype κ] [DecidableEq κ] {d k : ℕ}
    (idx : (Fin k → Fin d) ≃ κ) {e : κ} {x : κ → ℂ} {F : Set (κ → ℤ)}
    {pool : Finset ℕ} [∀ l : ↥pool, Fact l.val.Prime] {p n q : ℕ}
    (hs : ConditionedAt e x F pool p k n q)
    (B : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (h : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val F) (B l))
    (D : ℕ) (hD : D ≤ ∏ l ∈ pool, l) :
    let m := sampledIndex F pool q
    let N := m ^ k
    ∃ S : AddSubgroup (κ → ZMod N), S.index = m ∧
      (∀ [NeZero N] [Fintype S], sampledBounds x m k N S) ∧
      let S' := S.map (permute idx N).toAddMonoidHom
      (∀ (γ : CoordinateAut (Fin k → Fin d) N)
        (U : Submodule ℚ ((Fin k → Fin d) → ℚ)),
        finrank ℚ U < finrank ℚ (equationSpace ℚ F) →
        D ≤ (S'.map γ.toAddEquiv.toAddMonoidHom ⊔
          (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index) ∧
      ∀ (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
        (U : Submodule ℚ ((Fin k → Fin d) → ℚ)),
        finrank ℚ U < finrank ℚ (equationSpace ℚ F) →
        D ≤ (relabelGroup g S' ⊔ (lattice U).toAddSubgroup.map (reduceIntegral N)).index := by
  obtain ⟨S,hi,bs,hidx⟩ := conditioned_smaller_index hs B h D hD
  have H := orbitSmallerIndex idx S hidx
  exact ⟨S,hi,bs,H,stopping_relabel_index H⟩
#print axioms orbitSmallerIndex
#print axioms orbitConditionedIndex
end Q484.Height
